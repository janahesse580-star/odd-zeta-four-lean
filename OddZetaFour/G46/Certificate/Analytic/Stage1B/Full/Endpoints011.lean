import OddZetaFour.G46.Certificate.Analytic.Stage1B.Full.Data

namespace OddZetaFour.G46.Certificate.Analytic.Stage1B.Full

open OddZetaFour.G46.Certificate.Analytic

set_option maxHeartbeats 0
set_option maxRecDepth 10000

private def endpoints011Row176 : EndpointRow := ⟨⟨240619219950336, 104570880000000⟩, -492053694370385295555⟩
private theorem endpoints011Row176Checked : (checkEndpointRow trans circles) endpoints011Row176 = true := by decide +kernel

private def endpoints011Row177 : EndpointRow := ⟨⟨240941877551616, 105512960000000⟩, -492042700837205754605⟩
private theorem endpoints011Row177Checked : (checkEndpointRow trans circles) endpoints011Row177 = true := by decide +kernel

private def endpoints011Row178 : EndpointRow := ⟨⟨241587192754176, 107397120000000⟩, -492322007306555542550⟩
private theorem endpoints011Row178Checked : (checkEndpointRow trans circles) endpoints011Row178 = true := by decide +kernel

private def endpoints011Row179 : EndpointRow := ⟨⟨242877823159296, 111165440000000⟩, -494605975267748838751⟩
private theorem endpoints011Row179Checked : (checkEndpointRow trans circles) endpoints011Row179 = true := by decide +kernel

private def endpoints011Row180 : EndpointRow := ⟨⟨244168453564416, 114933760000000⟩, -498167905141545402993⟩
private theorem endpoints011Row180Checked : (checkEndpointRow trans circles) endpoints011Row180 = true := by decide +kernel

private def endpoints011Row181 : EndpointRow := ⟨⟨246749714374656, 122470400000000⟩, -507818094425001589679⟩
private theorem endpoints011Row181Checked : (checkEndpointRow trans circles) endpoints011Row181 = true := by decide +kernel

private def endpoints011Row182 : EndpointRow := ⟨⟨256559735762944, 141312000000000⟩, -542911970566661663664⟩
private theorem endpoints011Row182Checked : (checkEndpointRow trans circles) endpoints011Row182 = true := by decide +kernel

private def endpoints011Row183 : EndpointRow := ⟨⟨266369757151232, 160153600000000⟩, -586588976835342608220⟩
private theorem endpoints011Row183Checked : (checkEndpointRow trans circles) endpoints011Row183 = true := by decide +kernel

private def endpoints011Row184 : EndpointRow := ⟨⟨274976139730944, 235520000000000⟩, -788817198404501651359⟩
private theorem endpoints011Row184Checked : (checkEndpointRow trans circles) endpoints011Row184 = true := by decide +kernel

private def endpoints011Row185 : EndpointRow := ⟨⟨285816097521664, 376832000000000⟩, -1235804903052315646357⟩
private theorem endpoints011Row185Checked : (checkEndpointRow trans circles) endpoints011Row185 = true := by decide +kernel

private def endpoints011Row186 : EndpointRow := ⟨⟨287261425258496, 565248000000000⟩, -1863719614520146026480⟩
private theorem endpoints011Row186Checked : (checkEndpointRow trans circles) endpoints011Row186 = true := by decide +kernel

private def endpoints011Row187 : EndpointRow := ⟨⟨288706752995328, 753664000000000⟩, -2497094646135242480463⟩
private theorem endpoints011Row187Checked : (checkEndpointRow trans circles) endpoints011Row187 = true := by decide +kernel

private def endpoints011Row188 : EndpointRow := ⟨⟨288706752995328, 1318912000000000⟩, -4391187313256564497458⟩
private theorem endpoints011Row188Checked : (checkEndpointRow trans circles) endpoints011Row188 = true := by decide +kernel

def endpoints011 : List EndpointRow := [endpoints011Row176, endpoints011Row177, endpoints011Row178, endpoints011Row179, endpoints011Row180, endpoints011Row181, endpoints011Row182, endpoints011Row183, endpoints011Row184, endpoints011Row185, endpoints011Row186, endpoints011Row187, endpoints011Row188]

theorem endpoints011Checked : endpoints011.all (checkEndpointRow trans circles) = true := by
  simp only [endpoints011, List.all_cons, List.all_nil, endpoints011Row176Checked, endpoints011Row177Checked, endpoints011Row178Checked, endpoints011Row179Checked, endpoints011Row180Checked, endpoints011Row181Checked, endpoints011Row182Checked, endpoints011Row183Checked, endpoints011Row184Checked, endpoints011Row185Checked, endpoints011Row186Checked, endpoints011Row187Checked, endpoints011Row188Checked, Bool.true_and]

end OddZetaFour.G46.Certificate.Analytic.Stage1B.Full
