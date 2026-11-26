import OddZetaFour.G46.Certificate.Arithmetic

namespace OddZetaFour.G46.Certificate

structure ShortRow where
  a : Endpt
  b : Endpt
  q : Nat
  cutoff : Int
  upperNum : Int
  upperDen : Nat
  deriving Repr

def shortPenalty (r p D : Int) (q : Nat) (cutoff : Int) (isolated : Bool) : Int :=
  let beta : Int := radii.foldl (fun s (v,m) => s+m*(2*v*D/p)) 0 -
    zeroBands.foldl (fun s (a,b) => s+2*((b-a)*D/p)) 0
  let m1 := multiplicity r D
  let m2 := multiplicity (p-r) D
  let m := m1+m2
  let z := countZeros r p D
  let regular := m2 == 0 && (31*D+r)/p == 0
  let baseline := beta+z-m-4
  let head := max 0 (5-evalZeros (p-r) D)
  let cost := fun slot (a : Nat) => max 0 (cutoff-slot+2*(min a q : Nat))
  let suffix := List.range m.toNat
  let plain := suffix.foldl (fun (s : Int) (a : Nat) =>
    let v := if regular then
        if m-1 ≤ z then beta+z-m+1+2*(a : Int) else beta
      else baseline+2*(a : Int)
    s+cost v a) 0
  if isolated && !regular && m2 == 0 then
    let split := suffix.foldl (fun (s : Int) (a : Nat) =>
      let v := if (a : Int) < head then min beta (baseline+2*(a : Int)) else beta
      s+cost v a) 0
    min plain split
  else plain

/-- Short-window support-line check for one frozen row, with the choice of
isolated-node rule determined by the frequency band. -/
def checkShortRow (r : ShortRow) : Bool :=
  let (p,D) := midpointParts r.a r.b
  let walls := 0 :: (p/2) :: endpoints.map (fun v => min ((v*D)%p) ((-v*D)%p))
  let isolated := 31*r.a.den ≤ r.a.num
  let kmax := (140*D/p).toNat
  let basis : Int := (List.range (kmax-r.q)).foldl (fun b j => b+140*D-
    (r.q+j+1 : Nat)*p) 0
  let penalty : Int := (segments walls).foldl (fun s (l,u) =>
    s+(u-l)*shortPenalty ((l+u)/2) p D r.q r.cutoff isolated) 0
  let (wn,wd) := widthParts r.a r.b
  validInterval r.a r.b && 25*r.a.den ≤ r.a.num &&
    r.b.num ≤ 46*r.b.den && (isolated || r.b.num ≤ 31*r.b.den) &&
    r.q ≤ kmax && r.upperDen != 0 &&
    (basis-70*D*r.cutoff+penalty)*wn*r.upperDen ≤
      r.upperNum*wd*D*3220

end OddZetaFour.G46.Certificate



