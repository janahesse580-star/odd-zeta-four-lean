import OddZetaFour.G46.Certificate.Analytic.Stage1B.Full.Data

namespace OddZetaFour.G46.Certificate.Analytic.Stage1B.Full

open OddZetaFour.G46.Certificate.Analytic

set_option maxHeartbeats 0
set_option maxRecDepth 10000

private def endpoints005Row080 : EndpointRow := ⟨⟨208896962278400, 35092480000000⟩, -492160101725942715036⟩
private theorem endpoints005Row080Checked : (checkEndpointRow trans circles) endpoints005Row080 = true := by decide +kernel

private def endpoints005Row081 : EndpointRow := ⟨⟨209325362724864, 35799040000000⟩, -492060319486265889526⟩
private theorem endpoints005Row081Checked : (checkEndpointRow trans circles) endpoints005Row081 = true := by decide +kernel

private def endpoints005Row082 : EndpointRow := ⟨⟨209753763171328, 36505600000000⟩, -491995567020683192271⟩
private theorem endpoints005Row082Checked : (checkEndpointRow trans circles) endpoints005Row082 = true := by decide +kernel

private def endpoints005Row083 : EndpointRow := ⟨⟨210182163617792, 37212160000000⟩, -492142115635768081517⟩
private theorem endpoints005Row083Checked : (checkEndpointRow trans circles) endpoints005Row083 = true := by decide +kernel

private def endpoints005Row084 : EndpointRow := ⟨⟨210610564064256, 37918720000000⟩, -492098740335040328351⟩
private theorem endpoints005Row084Checked : (checkEndpointRow trans circles) endpoints005Row084 = true := by decide +kernel

private def endpoints005Row085 : EndpointRow := ⟨⟨211038964510720, 38625280000000⟩, -492310197124034152314⟩
private theorem endpoints005Row085Checked : (checkEndpointRow trans circles) endpoints005Row085 = true := by decide +kernel

private def endpoints005Row086 : EndpointRow := ⟨⟨211253164733952, 38978560000000⟩, -491997017517464778956⟩
private theorem endpoints005Row086Checked : (checkEndpointRow trans circles) endpoints005Row086 = true := by decide +kernel

private def endpoints005Row087 : EndpointRow := ⟨⟨211467364957184, 39331840000000⟩, -492203890452988643045⟩
private theorem endpoints005Row087Checked : (checkEndpointRow trans circles) endpoints005Row087 = true := by decide +kernel

private def endpoints005Row088 : EndpointRow := ⟨⟨211895765403648, 40038400000000⟩, -492182153361946394449⟩
private theorem endpoints005Row088Checked : (checkEndpointRow trans circles) endpoints005Row088 = true := by decide +kernel

private def endpoints005Row089 : EndpointRow := ⟨⟨212324165850112, 40744960000000⟩, -492305495572527649178⟩
private theorem endpoints005Row089Checked : (checkEndpointRow trans circles) endpoints005Row089 = true := by decide +kernel

private def endpoints005Row090 : EndpointRow := ⟨⟨212752566296576, 41451520000000⟩, -492102192710495548186⟩
private theorem endpoints005Row090Checked : (checkEndpointRow trans circles) endpoints005Row090 = true := by decide +kernel

private def endpoints005Row091 : EndpointRow := ⟨⟨213003519086080, 41922560000000⟩, -491996099732963766647⟩
private theorem endpoints005Row091Checked : (checkEndpointRow trans circles) endpoints005Row091 = true := by decide +kernel

private def endpoints005Row092 : EndpointRow := ⟨⟨213254471875584, 42393600000000⟩, -492172717321383579807⟩
private theorem endpoints005Row092Checked : (checkEndpointRow trans circles) endpoints005Row092 = true := by decide +kernel

private def endpoints005Row093 : EndpointRow := ⟨⟨213756377454592, 43335680000000⟩, -492198327490861801019⟩
private theorem endpoints005Row093Checked : (checkEndpointRow trans circles) endpoints005Row093 = true := by decide +kernel

private def endpoints005Row094 : EndpointRow := ⟨⟨214007330244096, 43806720000000⟩, -492232320718232114322⟩
private theorem endpoints005Row094Checked : (checkEndpointRow trans circles) endpoints005Row094 = true := by decide +kernel

private def endpoints005Row095 : EndpointRow := ⟨⟨214258283033600, 44277760000000⟩, -492023185148791173571⟩
private theorem endpoints005Row095Checked : (checkEndpointRow trans circles) endpoints005Row095 = true := by decide +kernel

def endpoints005 : List EndpointRow := [endpoints005Row080, endpoints005Row081, endpoints005Row082, endpoints005Row083, endpoints005Row084, endpoints005Row085, endpoints005Row086, endpoints005Row087, endpoints005Row088, endpoints005Row089, endpoints005Row090, endpoints005Row091, endpoints005Row092, endpoints005Row093, endpoints005Row094, endpoints005Row095]

theorem endpoints005Checked : endpoints005.all (checkEndpointRow trans circles) = true := by
  simp only [endpoints005, List.all_cons, List.all_nil, endpoints005Row080Checked, endpoints005Row081Checked, endpoints005Row082Checked, endpoints005Row083Checked, endpoints005Row084Checked, endpoints005Row085Checked, endpoints005Row086Checked, endpoints005Row087Checked, endpoints005Row088Checked, endpoints005Row089Checked, endpoints005Row090Checked, endpoints005Row091Checked, endpoints005Row092Checked, endpoints005Row093Checked, endpoints005Row094Checked, endpoints005Row095Checked, Bool.true_and]

end OddZetaFour.G46.Certificate.Analytic.Stage1B.Full
