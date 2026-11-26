import OddZetaFour.G46.Certificate.Analytic.Stage1B.Full.Data

namespace OddZetaFour.G46.Certificate.Analytic.Stage1B.Full

open OddZetaFour.G46.Certificate.Analytic

set_option maxHeartbeats 0
set_option maxRecDepth 10000

private def endpoints010Row160 : EndpointRow := ⟨⟨235453839582208, 89968640000000⟩, -492046285593333661869⟩
private theorem endpoints010Row160Checked : (checkEndpointRow trans circles) endpoints010Row160 = true := by decide +kernel

private def endpoints010Row161 : EndpointRow := ⟨⟨235939255357952, 91146240000000⟩, -492135244429070931303⟩
private theorem endpoints010Row161Checked : (checkEndpointRow trans circles) endpoints010Row161 = true := by decide +kernel

private def endpoints010Row162 : EndpointRow := ⟨⟨236181963245824, 91735040000000⟩, -492073773810660225468⟩
private theorem endpoints010Row162Checked : (checkEndpointRow trans circles) endpoints010Row162 = true := by decide +kernel

private def endpoints010Row163 : EndpointRow := ⟨⟨236424671133696, 92323840000000⟩, -492008201567466667492⟩
private theorem endpoints010Row163Checked : (checkEndpointRow trans circles) endpoints010Row163 = true := by decide +kernel

private def endpoints010Row164 : EndpointRow := ⟨⟨236747328734976, 93265920000000⟩, -491996730415629469774⟩
private theorem endpoints010Row164Checked : (checkEndpointRow trans circles) endpoints010Row164 = true := by decide +kernel

private def endpoints010Row165 : EndpointRow := ⟨⟨237069986336256, 94208000000000⟩, -492011855875488939493⟩
private theorem endpoints010Row165Checked : (checkEndpointRow trans circles) endpoints010Row165 = true := by decide +kernel

private def endpoints010Row166 : EndpointRow := ⟨⟨237392643937536, 95150080000000⟩, -492013821737151071974⟩
private theorem endpoints010Row166Checked : (checkEndpointRow trans circles) endpoints010Row166 = true := by decide +kernel

private def endpoints010Row167 : EndpointRow := ⟨⟨237715301538816, 96092160000000⟩, -492034674012999508656⟩
private theorem endpoints010Row167Checked : (checkEndpointRow trans circles) endpoints010Row167 = true := by decide +kernel

private def endpoints010Row168 : EndpointRow := ⟨⟨238037959140096, 97034240000000⟩, -492061898390093396617⟩
private theorem endpoints010Row168Checked : (checkEndpointRow trans circles) endpoints010Row168 = true := by decide +kernel

private def endpoints010Row169 : EndpointRow := ⟨⟨238360616741376, 97976320000000⟩, -492070192176416889215⟩
private theorem endpoints010Row169Checked : (checkEndpointRow trans circles) endpoints010Row169 = true := by decide +kernel

private def endpoints010Row170 : EndpointRow := ⟨⟨238683274342656, 98918400000000⟩, -492021543175809478147⟩
private theorem endpoints010Row170Checked : (checkEndpointRow trans circles) endpoints010Row170 = true := by decide +kernel

private def endpoints010Row171 : EndpointRow := ⟨⟨239005931943936, 99860480000000⟩, -492031016546775792550⟩
private theorem endpoints010Row171Checked : (checkEndpointRow trans circles) endpoints010Row171 = true := by decide +kernel

private def endpoints010Row172 : EndpointRow := ⟨⟨239328589545216, 100802560000000⟩, -492013754796946690508⟩
private theorem endpoints010Row172Checked : (checkEndpointRow trans circles) endpoints010Row172 = true := by decide +kernel

private def endpoints010Row173 : EndpointRow := ⟨⟨239651247146496, 101744640000000⟩, -492013161415646659853⟩
private theorem endpoints010Row173Checked : (checkEndpointRow trans circles) endpoints010Row173 = true := by decide +kernel

private def endpoints010Row174 : EndpointRow := ⟨⟨239973904747776, 102686720000000⟩, -492014745904748128714⟩
private theorem endpoints010Row174Checked : (checkEndpointRow trans circles) endpoints010Row174 = true := by decide +kernel

private def endpoints010Row175 : EndpointRow := ⟨⟨240296562349056, 103628800000000⟩, -492006935745267093589⟩
private theorem endpoints010Row175Checked : (checkEndpointRow trans circles) endpoints010Row175 = true := by decide +kernel

def endpoints010 : List EndpointRow := [endpoints010Row160, endpoints010Row161, endpoints010Row162, endpoints010Row163, endpoints010Row164, endpoints010Row165, endpoints010Row166, endpoints010Row167, endpoints010Row168, endpoints010Row169, endpoints010Row170, endpoints010Row171, endpoints010Row172, endpoints010Row173, endpoints010Row174, endpoints010Row175]

theorem endpoints010Checked : endpoints010.all (checkEndpointRow trans circles) = true := by
  simp only [endpoints010, List.all_cons, List.all_nil, endpoints010Row160Checked, endpoints010Row161Checked, endpoints010Row162Checked, endpoints010Row163Checked, endpoints010Row164Checked, endpoints010Row165Checked, endpoints010Row166Checked, endpoints010Row167Checked, endpoints010Row168Checked, endpoints010Row169Checked, endpoints010Row170Checked, endpoints010Row171Checked, endpoints010Row172Checked, endpoints010Row173Checked, endpoints010Row174Checked, endpoints010Row175Checked, Bool.true_and]

end OddZetaFour.G46.Certificate.Analytic.Stage1B.Full
