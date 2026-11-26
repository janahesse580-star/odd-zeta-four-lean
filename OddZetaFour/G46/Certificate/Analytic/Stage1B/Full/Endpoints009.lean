import OddZetaFour.G46.Certificate.Analytic.Stage1B.Full.Data

namespace OddZetaFour.G46.Certificate.Analytic.Stage1B.Full

open OddZetaFour.G46.Certificate.Analytic

set_option maxHeartbeats 0
set_option maxRecDepth 10000

private def endpoints009Row144 : EndpointRow := ⟨⟨230599681824768, 78192640000000⟩, -492114234653985144521⟩
private theorem endpoints009Row144Checked : (checkEndpointRow trans circles) endpoints009Row144 = true := by decide +kernel

private def endpoints009Row145 : EndpointRow := ⟨⟨231085097600512, 79370240000000⟩, -492034317877521844151⟩
private theorem endpoints009Row145Checked : (checkEndpointRow trans circles) endpoints009Row145 = true := by decide +kernel

private def endpoints009Row146 : EndpointRow := ⟨⟨231327805488384, 79959040000000⟩, -492123227731993472109⟩
private theorem endpoints009Row146Checked : (checkEndpointRow trans circles) endpoints009Row146 = true := by decide +kernel

private def endpoints009Row147 : EndpointRow := ⟨⟨231570513376256, 80547840000000⟩, -492021592300423413228⟩
private theorem endpoints009Row147Checked : (checkEndpointRow trans circles) endpoints009Row147 = true := by decide +kernel

private def endpoints009Row148 : EndpointRow := ⟨⟨231813221264128, 81136640000000⟩, -492037793539307636099⟩
private theorem endpoints009Row148Checked : (checkEndpointRow trans circles) endpoints009Row148 = true := by decide +kernel

private def endpoints009Row149 : EndpointRow := ⟨⟨232055929152000, 81725440000000⟩, -492113508474671752865⟩
private theorem endpoints009Row149Checked : (checkEndpointRow trans circles) endpoints009Row149 = true := by decide +kernel

private def endpoints009Row150 : EndpointRow := ⟨⟨232541344927744, 82903040000000⟩, -492020272984777665671⟩
private theorem endpoints009Row150Checked : (checkEndpointRow trans circles) endpoints009Row150 = true := by decide +kernel

private def endpoints009Row151 : EndpointRow := ⟨⟨232784052815616, 83491840000000⟩, -492099908299873995185⟩
private theorem endpoints009Row151Checked : (checkEndpointRow trans circles) endpoints009Row151 = true := by decide +kernel

private def endpoints009Row152 : EndpointRow := ⟨⟨233026760703488, 84080640000000⟩, -492022999006653844880⟩
private theorem endpoints009Row152Checked : (checkEndpointRow trans circles) endpoints009Row152 = true := by decide +kernel

private def endpoints009Row153 : EndpointRow := ⟨⟨233269468591360, 84669440000000⟩, -492026935692915579963⟩
private theorem endpoints009Row153Checked : (checkEndpointRow trans circles) endpoints009Row153 = true := by decide +kernel

private def endpoints009Row154 : EndpointRow := ⟨⟨233512176479232, 85258240000000⟩, -492086288283974035659⟩
private theorem endpoints009Row154Checked : (checkEndpointRow trans circles) endpoints009Row154 = true := by decide +kernel

private def endpoints009Row155 : EndpointRow := ⟨⟨233997592254976, 86435840000000⟩, -492013147826291934444⟩
private theorem endpoints009Row155Checked : (checkEndpointRow trans circles) endpoints009Row155 = true := by decide +kernel

private def endpoints009Row156 : EndpointRow := ⟨⟨234483008030720, 87613440000000⟩, -492055762895159501459⟩
private theorem endpoints009Row156Checked : (checkEndpointRow trans circles) endpoints009Row156 = true := by decide +kernel

private def endpoints009Row157 : EndpointRow := ⟨⟨234725715918592, 88202240000000⟩, -492012884470898913089⟩
private theorem endpoints009Row157Checked : (checkEndpointRow trans circles) endpoints009Row157 = true := by decide +kernel

private def endpoints009Row158 : EndpointRow := ⟨⟨234968423806464, 88791040000000⟩, -492019612532027175793⟩
private theorem endpoints009Row158Checked : (checkEndpointRow trans circles) endpoints009Row158 = true := by decide +kernel

private def endpoints009Row159 : EndpointRow := ⟨⟨235211131694336, 89379840000000⟩, -492098218273116932411⟩
private theorem endpoints009Row159Checked : (checkEndpointRow trans circles) endpoints009Row159 = true := by decide +kernel

def endpoints009 : List EndpointRow := [endpoints009Row144, endpoints009Row145, endpoints009Row146, endpoints009Row147, endpoints009Row148, endpoints009Row149, endpoints009Row150, endpoints009Row151, endpoints009Row152, endpoints009Row153, endpoints009Row154, endpoints009Row155, endpoints009Row156, endpoints009Row157, endpoints009Row158, endpoints009Row159]

theorem endpoints009Checked : endpoints009.all (checkEndpointRow trans circles) = true := by
  simp only [endpoints009, List.all_cons, List.all_nil, endpoints009Row144Checked, endpoints009Row145Checked, endpoints009Row146Checked, endpoints009Row147Checked, endpoints009Row148Checked, endpoints009Row149Checked, endpoints009Row150Checked, endpoints009Row151Checked, endpoints009Row152Checked, endpoints009Row153Checked, endpoints009Row154Checked, endpoints009Row155Checked, endpoints009Row156Checked, endpoints009Row157Checked, endpoints009Row158Checked, endpoints009Row159Checked, Bool.true_and]

end OddZetaFour.G46.Certificate.Analytic.Stage1B.Full
