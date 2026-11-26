import OddZetaFour.G46.Certificate.Analytic.Stage1B.Full.Data

namespace OddZetaFour.G46.Certificate.Analytic.Stage1B.Full

open OddZetaFour.G46.Certificate.Analytic

set_option maxHeartbeats 0
set_option maxRecDepth 10000

private def endpoints007Row112 : EndpointRow := ⟨⟨220783055560704, 56524800000000⟩, -491994559554664783983⟩
private theorem endpoints007Row112Checked : (checkEndpointRow trans circles) endpoints007Row112 = true := by decide +kernel

private def endpoints007Row113 : EndpointRow := ⟨⟨221275240758272, 57584640000000⟩, -492018676204008911962⟩
private theorem endpoints007Row113Checked : (checkEndpointRow trans circles) endpoints007Row113 = true := by decide +kernel

private def endpoints007Row114 : EndpointRow := ⟨⟨221521333357056, 58114560000000⟩, -492173447766965359309⟩
private theorem endpoints007Row114Checked : (checkEndpointRow trans circles) endpoints007Row114 = true := by decide +kernel

private def endpoints007Row115 : EndpointRow := ⟨⟨221767425955840, 58644480000000⟩, -492259704118334558875⟩
private theorem endpoints007Row115Checked : (checkEndpointRow trans circles) endpoints007Row115 = true := by decide +kernel

private def endpoints007Row116 : EndpointRow := ⟨⟨222259611153408, 59704320000000⟩, -492242683820542774008⟩
private theorem endpoints007Row116Checked : (checkEndpointRow trans circles) endpoints007Row116 = true := by decide +kernel

private def endpoints007Row117 : EndpointRow := ⟨⟨222505703752192, 60234240000000⟩, -492060528896760120498⟩
private theorem endpoints007Row117Checked : (checkEndpointRow trans circles) endpoints007Row117 = true := by decide +kernel

private def endpoints007Row118 : EndpointRow := ⟨⟨222751796350976, 60764160000000⟩, -492030099306882995505⟩
private theorem endpoints007Row118Checked : (checkEndpointRow trans circles) endpoints007Row118 = true := by decide +kernel

private def endpoints007Row119 : EndpointRow := ⟨⟨222997888949760, 61294080000000⟩, -492161246444590799443⟩
private theorem endpoints007Row119Checked : (checkEndpointRow trans circles) endpoints007Row119 = true := by decide +kernel

private def endpoints007Row120 : EndpointRow := ⟨⟨223243981548544, 61824000000000⟩, -492013316212702191354⟩
private theorem endpoints007Row120Checked : (checkEndpointRow trans circles) endpoints007Row120 = true := by decide +kernel

private def endpoints007Row121 : EndpointRow := ⟨⟨223490074147328, 62353920000000⟩, -492052476063622717258⟩
private theorem endpoints007Row121Checked : (checkEndpointRow trans circles) endpoints007Row121 = true := by decide +kernel

private def endpoints007Row122 : EndpointRow := ⟨⟨223736166746112, 62883840000000⟩, -492090349517924616028⟩
private theorem endpoints007Row122Checked : (checkEndpointRow trans circles) endpoints007Row122 = true := by decide +kernel

private def endpoints007Row123 : EndpointRow := ⟨⟨223982259344896, 63413760000000⟩, -492000255715159011049⟩
private theorem endpoints007Row123Checked : (checkEndpointRow trans circles) endpoints007Row123 = true := by decide +kernel

private def endpoints007Row124 : EndpointRow := ⟨⟨224228351943680, 63943680000000⟩, -492162473513229916744⟩
private theorem endpoints007Row124Checked : (checkEndpointRow trans circles) endpoints007Row124 = true := by decide +kernel

private def endpoints007Row125 : EndpointRow := ⟨⟨224720537141248, 65003520000000⟩, -492260891200397727960⟩
private theorem endpoints007Row125Checked : (checkEndpointRow trans circles) endpoints007Row125 = true := by decide +kernel

private def endpoints007Row126 : EndpointRow := ⟨⟨224966629740032, 65533440000000⟩, -492122740479341802698⟩
private theorem endpoints007Row126Checked : (checkEndpointRow trans circles) endpoints007Row126 = true := by decide +kernel

private def endpoints007Row127 : EndpointRow := ⟨⟨225212722338816, 66063360000000⟩, -492025741915391366100⟩
private theorem endpoints007Row127Checked : (checkEndpointRow trans circles) endpoints007Row127 = true := by decide +kernel

def endpoints007 : List EndpointRow := [endpoints007Row112, endpoints007Row113, endpoints007Row114, endpoints007Row115, endpoints007Row116, endpoints007Row117, endpoints007Row118, endpoints007Row119, endpoints007Row120, endpoints007Row121, endpoints007Row122, endpoints007Row123, endpoints007Row124, endpoints007Row125, endpoints007Row126, endpoints007Row127]

theorem endpoints007Checked : endpoints007.all (checkEndpointRow trans circles) = true := by
  simp only [endpoints007, List.all_cons, List.all_nil, endpoints007Row112Checked, endpoints007Row113Checked, endpoints007Row114Checked, endpoints007Row115Checked, endpoints007Row116Checked, endpoints007Row117Checked, endpoints007Row118Checked, endpoints007Row119Checked, endpoints007Row120Checked, endpoints007Row121Checked, endpoints007Row122Checked, endpoints007Row123Checked, endpoints007Row124Checked, endpoints007Row125Checked, endpoints007Row126Checked, endpoints007Row127Checked, Bool.true_and]

end OddZetaFour.G46.Certificate.Analytic.Stage1B.Full
