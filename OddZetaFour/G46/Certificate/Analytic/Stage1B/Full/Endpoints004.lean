import OddZetaFour.G46.Certificate.Analytic.Stage1B.Full.Data

namespace OddZetaFour.G46.Certificate.Analytic.Stage1B.Full

open OddZetaFour.G46.Certificate.Analytic

set_option maxHeartbeats 0
set_option maxRecDepth 10000

private def endpoints004Row064 : EndpointRow := ⟨⟨202710753660928, 25436160000000⟩, -492131224044048806459⟩
private theorem endpoints004Row064Checked : (checkEndpointRow trans circles) endpoints004Row064 = true := by decide +kernel

private def endpoints004Row065 : EndpointRow := ⟨⟨203109179347456, 26024960000000⟩, -492305630634975030015⟩
private theorem endpoints004Row065Checked : (checkEndpointRow trans circles) endpoints004Row065 = true := by decide +kernel

private def endpoints004Row066 : EndpointRow := ⟨⟨203507605033984, 26613760000000⟩, -492037990328623413736⟩
private theorem endpoints004Row066Checked : (checkEndpointRow trans circles) endpoints004Row066 = true := by decide +kernel

private def endpoints004Row067 : EndpointRow := ⟨⟨203906030720512, 27202560000000⟩, -492074555457325024535⟩
private theorem endpoints004Row067Checked : (checkEndpointRow trans circles) endpoints004Row067 = true := by decide +kernel

private def endpoints004Row068 : EndpointRow := ⟨⟨204304456407040, 27791360000000⟩, -492276195674417606983⟩
private theorem endpoints004Row068Checked : (checkEndpointRow trans circles) endpoints004Row068 = true := by decide +kernel

private def endpoints004Row069 : EndpointRow := ⟨⟨204702882093568, 28380160000000⟩, -492047817902834114727⟩
private theorem endpoints004Row069Checked : (checkEndpointRow trans circles) endpoints004Row069 = true := by decide +kernel

private def endpoints004Row070 : EndpointRow := ⟨⟨205101307780096, 28968960000000⟩, -492007153239913495543⟩
private theorem endpoints004Row070Checked : (checkEndpointRow trans circles) endpoints004Row070 = true := by decide +kernel

private def endpoints004Row071 : EndpointRow := ⟨⟨205499733466624, 29557760000000⟩, -492061110938229730170⟩
private theorem endpoints004Row071Checked : (checkEndpointRow trans circles) endpoints004Row071 = true := by decide +kernel

private def endpoints004Row072 : EndpointRow := ⟨⟨205898159153152, 30146560000000⟩, -492285479295934397677⟩
private theorem endpoints004Row072Checked : (checkEndpointRow trans circles) endpoints004Row072 = true := by decide +kernel

private def endpoints004Row073 : EndpointRow := ⟨⟨206112359376384, 30499840000000⟩, -491994534939297021517⟩
private theorem endpoints004Row073Checked : (checkEndpointRow trans circles) endpoints004Row073 = true := by decide +kernel

private def endpoints004Row074 : EndpointRow := ⟨⟨206326559599616, 30853120000000⟩, -492444778847771230186⟩
private theorem endpoints004Row074Checked : (checkEndpointRow trans circles) endpoints004Row074 = true := by decide +kernel

private def endpoints004Row075 : EndpointRow := ⟨⟨206754960046080, 31559680000000⟩, -492038763454311072811⟩
private theorem endpoints004Row075Checked : (checkEndpointRow trans circles) endpoints004Row075 = true := by decide +kernel

private def endpoints004Row076 : EndpointRow := ⟨⟨207183360492544, 32266240000000⟩, -491999271472274677531⟩
private theorem endpoints004Row076Checked : (checkEndpointRow trans circles) endpoints004Row076 = true := by decide +kernel

private def endpoints004Row077 : EndpointRow := ⟨⟨207611760939008, 32972800000000⟩, -492006819636783302441⟩
private theorem endpoints004Row077Checked : (checkEndpointRow trans circles) endpoints004Row077 = true := by decide +kernel

private def endpoints004Row078 : EndpointRow := ⟨⟨208040161385472, 33679360000000⟩, -492223305014142944417⟩
private theorem endpoints004Row078Checked : (checkEndpointRow trans circles) endpoints004Row078 = true := by decide +kernel

private def endpoints004Row079 : EndpointRow := ⟨⟨208468561831936, 34385920000000⟩, -492237831037643017460⟩
private theorem endpoints004Row079Checked : (checkEndpointRow trans circles) endpoints004Row079 = true := by decide +kernel

def endpoints004 : List EndpointRow := [endpoints004Row064, endpoints004Row065, endpoints004Row066, endpoints004Row067, endpoints004Row068, endpoints004Row069, endpoints004Row070, endpoints004Row071, endpoints004Row072, endpoints004Row073, endpoints004Row074, endpoints004Row075, endpoints004Row076, endpoints004Row077, endpoints004Row078, endpoints004Row079]

theorem endpoints004Checked : endpoints004.all (checkEndpointRow trans circles) = true := by
  simp only [endpoints004, List.all_cons, List.all_nil, endpoints004Row064Checked, endpoints004Row065Checked, endpoints004Row066Checked, endpoints004Row067Checked, endpoints004Row068Checked, endpoints004Row069Checked, endpoints004Row070Checked, endpoints004Row071Checked, endpoints004Row072Checked, endpoints004Row073Checked, endpoints004Row074Checked, endpoints004Row075Checked, endpoints004Row076Checked, endpoints004Row077Checked, endpoints004Row078Checked, endpoints004Row079Checked, Bool.true_and]

end OddZetaFour.G46.Certificate.Analytic.Stage1B.Full
