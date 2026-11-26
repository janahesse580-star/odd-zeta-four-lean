import OddZetaFour.G46.Certificate.Analytic.FastGeometry

namespace OddZetaFour.G46.Certificate.Analytic

structure EndpointRow where
  point : IntPoint
  upper : Int
  deriving Inhabited

structure IndexedPanel where
  edge : Nat
  leftIndex : Nat
  rightIndex : Nat
  leftNum : Int
  leftDen : Int
  rightNum : Int
  rightDen : Int
  lower : Int
  deriving Inhabited

def checkEndpointRow (trans : FastTrans) (circles : List FastCircle) (row : EndpointRow) : Bool :=
  checkEndpointUpper trans circles row.point row.upper

def checkIndexedPanel (knots : List IntPoint) (endpoints : List EndpointRow)
    (circles : List FastCircle) (scalarCap : Int) (panel : IndexedPanel) : Bool :=
  match knots[panel.edge]?, knots[panel.edge+1]?, endpoints[panel.leftIndex]?,
      endpoints[panel.rightIndex]? with
  | some a, some b, some l, some r =>
    checkDyadicPoint l.point a b panel.leftNum panel.leftDen &&
    checkDyadicPoint r.point a b panel.rightNum panel.rightDen &&
    checkSecond circles l.point r.point panel.lower &&
    checkBoundedPanel l.upper r.upper panel.lower scalarCap
  | _, _, _, _ => false

private def checkRawPartition : Nat → Nat → Int → Int → List IndexedPanel → Bool
  | edge, last, n, _, [] => decide (edge = last ∧ n = 0)
  | edge, last, n, d, panel :: panels =>
    decide (panel.edge = edge ∧ n * panel.leftDen = panel.leftNum * d ∧
      0 < panel.leftDen ∧ 0 < panel.rightDen ∧
      panel.leftNum * panel.rightDen < panel.rightNum * panel.leftDen ∧
      panel.rightNum ≤ panel.rightDen) &&
    if panel.rightNum = panel.rightDen then
      checkRawPartition (edge+1) last 0 1 panels
    else checkRawPartition edge last panel.rightNum panel.rightDen panels

/-- The indexed pairs traverse every successive point, and their exact rational
parameters partition the full piecewise linear contour in order. -/
def checkIndexedCoverage (knots : List IntPoint) (endpoints : List EndpointRow)
    (panels : List IndexedPanel) : Bool :=
  decide (knots.length = 18 ∧ endpoints.length = 189 ∧ panels.length = 188) &&
  panels.zipIdx.all (fun (row,i) => decide (row.leftIndex = i ∧ row.rightIndex = i+1)) &&
  (endpoints.zip endpoints.tail).all (fun (a,b) => decide (a.point.y < b.point.y)) &&
  checkRawPartition 0 (knots.length-1) 0 1 panels

structure IndexedGeometryChecked (trans : FastTrans) (knots : List IntPoint)
    (endpoints : List EndpointRow) (circles : List FastCircle) (panels : List IndexedPanel)
    (scalarCap : Int) : Prop where
  table : FastTrans.check trans = true
  endpointsChecked : endpoints.all (checkEndpointRow trans circles) = true
  panelsChecked : panels.all (checkIndexedPanel knots endpoints circles scalarCap) = true
  coverage : checkIndexedCoverage knots endpoints panels = true

end OddZetaFour.G46.Certificate.Analytic
