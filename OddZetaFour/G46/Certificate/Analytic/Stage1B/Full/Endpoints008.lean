import OddZetaFour.G46.Certificate.Analytic.Stage1B.Full.Data

namespace OddZetaFour.G46.Certificate.Analytic.Stage1B.Full

open OddZetaFour.G46.Certificate.Analytic

set_option maxHeartbeats 0
set_option maxRecDepth 10000

private def endpoints008Row128 : EndpointRow := ⟨⟨225704907536384, 67123200000000⟩, -492004083822917144535⟩
private theorem endpoints008Row128Checked : (checkEndpointRow trans circles) endpoints008Row128 = true := by decide +kernel

private def endpoints008Row129 : EndpointRow := ⟨⟨226197092733952, 68183040000000⟩, -492003840436223322277⟩
private theorem endpoints008Row129Checked : (checkEndpointRow trans circles) endpoints008Row129 = true := by decide +kernel

private def endpoints008Row130 : EndpointRow := ⟨⟨226689277931520, 69242880000000⟩, -492023870292912649404⟩
private theorem endpoints008Row130Checked : (checkEndpointRow trans circles) endpoints008Row130 = true := by decide +kernel

private def endpoints008Row131 : EndpointRow := ⟨⟨227181463129088, 70302720000000⟩, -492075643459297696483⟩
private theorem endpoints008Row131Checked : (checkEndpointRow trans circles) endpoints008Row131 = true := by decide +kernel

private def endpoints008Row132 : EndpointRow := ⟨⟨227427555727872, 70832640000000⟩, -492069461669572948972⟩
private theorem endpoints008Row132Checked : (checkEndpointRow trans circles) endpoints008Row132 = true := by decide +kernel

private def endpoints008Row133 : EndpointRow := ⟨⟨227673648326656, 71362560000000⟩, -492231726860051557491⟩
private theorem endpoints008Row133Checked : (checkEndpointRow trans circles) endpoints008Row133 = true := by decide +kernel

private def endpoints008Row134 : EndpointRow := ⟨⟨228165833524224, 72422400000000⟩, -492226974824460832372⟩
private theorem endpoints008Row134Checked : (checkEndpointRow trans circles) endpoints008Row134 = true := by decide +kernel

private def endpoints008Row135 : EndpointRow := ⟨⟨228411926123008, 72952320000000⟩, -492047386600907111176⟩
private theorem endpoints008Row135Checked : (checkEndpointRow trans circles) endpoints008Row135 = true := by decide +kernel

private def endpoints008Row136 : EndpointRow := ⟨⟨228658018721792, 73482240000000⟩, -491999439298197611983⟩
private theorem endpoints008Row136Checked : (checkEndpointRow trans circles) endpoints008Row136 = true := by decide +kernel

private def endpoints008Row137 : EndpointRow := ⟨⟨228900726609664, 74071040000000⟩, -492159810098598514502⟩
private theorem endpoints008Row137Checked : (checkEndpointRow trans circles) endpoints008Row137 = true := by decide +kernel

private def endpoints008Row138 : EndpointRow := ⟨⟨229143434497536, 74659840000000⟩, -492185148336311380193⟩
private theorem endpoints008Row138Checked : (checkEndpointRow trans circles) endpoints008Row138 = true := by decide +kernel

private def endpoints008Row139 : EndpointRow := ⟨⟨229386142385408, 75248640000000⟩, -492005077259679037485⟩
private theorem endpoints008Row139Checked : (checkEndpointRow trans circles) endpoints008Row139 = true := by decide +kernel

private def endpoints008Row140 : EndpointRow := ⟨⟨229628850273280, 75837440000000⟩, -492026634472311909570⟩
private theorem endpoints008Row140Checked : (checkEndpointRow trans circles) endpoints008Row140 = true := by decide +kernel

private def endpoints008Row141 : EndpointRow := ⟨⟨229871558161152, 76426240000000⟩, -492116056807686859104⟩
private theorem endpoints008Row141Checked : (checkEndpointRow trans circles) endpoints008Row141 = true := by decide +kernel

private def endpoints008Row142 : EndpointRow := ⟨⟨230114266049024, 77015040000000⟩, -492027121334227454556⟩
private theorem endpoints008Row142Checked : (checkEndpointRow trans circles) endpoints008Row142 = true := by decide +kernel

private def endpoints008Row143 : EndpointRow := ⟨⟨230356973936896, 77603840000000⟩, -492022380698044382169⟩
private theorem endpoints008Row143Checked : (checkEndpointRow trans circles) endpoints008Row143 = true := by decide +kernel

def endpoints008 : List EndpointRow := [endpoints008Row128, endpoints008Row129, endpoints008Row130, endpoints008Row131, endpoints008Row132, endpoints008Row133, endpoints008Row134, endpoints008Row135, endpoints008Row136, endpoints008Row137, endpoints008Row138, endpoints008Row139, endpoints008Row140, endpoints008Row141, endpoints008Row142, endpoints008Row143]

theorem endpoints008Checked : endpoints008.all (checkEndpointRow trans circles) = true := by
  simp only [endpoints008, List.all_cons, List.all_nil, endpoints008Row128Checked, endpoints008Row129Checked, endpoints008Row130Checked, endpoints008Row131Checked, endpoints008Row132Checked, endpoints008Row133Checked, endpoints008Row134Checked, endpoints008Row135Checked, endpoints008Row136Checked, endpoints008Row137Checked, endpoints008Row138Checked, endpoints008Row139Checked, endpoints008Row140Checked, endpoints008Row141Checked, endpoints008Row142Checked, endpoints008Row143Checked, Bool.true_and]

end OddZetaFour.G46.Certificate.Analytic.Stage1B.Full
