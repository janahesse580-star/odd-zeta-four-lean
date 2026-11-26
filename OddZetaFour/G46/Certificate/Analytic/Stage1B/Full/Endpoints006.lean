import OddZetaFour.G46.Certificate.Analytic.Stage1B.Full.Data

namespace OddZetaFour.G46.Certificate.Analytic.Stage1B.Full

open OddZetaFour.G46.Certificate.Analytic

set_option maxHeartbeats 0
set_option maxRecDepth 10000

private def endpoints006Row096 : EndpointRow := ⟨⟨214760188612608, 45219840000000⟩, -492028414255294371262⟩
private theorem endpoints006Row096Checked : (checkEndpointRow trans circles) endpoints006Row096 = true := by decide +kernel

private def endpoints006Row097 : EndpointRow := ⟨⟨215011141402112, 45690880000000⟩, -492361451722122038538⟩
private theorem endpoints006Row097Checked : (checkEndpointRow trans circles) endpoints006Row097 = true := by decide +kernel

private def endpoints006Row098 : EndpointRow := ⟨⟨215262094191616, 46161920000000⟩, -492003460968167826502⟩
private theorem endpoints006Row098Checked : (checkEndpointRow trans circles) endpoints006Row098 = true := by decide +kernel

private def endpoints006Row099 : EndpointRow := ⟨⟨215763999770624, 47104000000000⟩, -492038822337605497069⟩
private theorem endpoints006Row099Checked : (checkEndpointRow trans circles) endpoints006Row099 = true := by decide +kernel

private def endpoints006Row100 : EndpointRow := ⟨⟨216265905349632, 48046080000000⟩, -492029860223524497275⟩
private theorem endpoints006Row100Checked : (checkEndpointRow trans circles) endpoints006Row100 = true := by decide +kernel

private def endpoints006Row101 : EndpointRow := ⟨⟨216767810928640, 48988160000000⟩, -492223675534222675070⟩
private theorem endpoints006Row101Checked : (checkEndpointRow trans circles) endpoints006Row101 = true := by decide +kernel

private def endpoints006Row102 : EndpointRow := ⟨⟨217018763718144, 49459200000000⟩, -492138426796684118909⟩
private theorem endpoints006Row102Checked : (checkEndpointRow trans circles) endpoints006Row102 = true := by decide +kernel

private def endpoints006Row103 : EndpointRow := ⟨⟨217269716507648, 49930240000000⟩, -492074298583158844049⟩
private theorem endpoints006Row103Checked : (checkEndpointRow trans circles) endpoints006Row103 = true := by decide +kernel

private def endpoints006Row104 : EndpointRow := ⟨⟨217771622086656, 50872320000000⟩, -492227990005523341327⟩
private theorem endpoints006Row104Checked : (checkEndpointRow trans circles) endpoints006Row104 = true := by decide +kernel

private def endpoints006Row105 : EndpointRow := ⟨⟨218022574876160, 51343360000000⟩, -492153591058150751396⟩
private theorem endpoints006Row105Checked : (checkEndpointRow trans circles) endpoints006Row105 = true := by decide +kernel

private def endpoints006Row106 : EndpointRow := ⟨⟨218273527665664, 51814400000000⟩, -492037666213481996950⟩
private theorem endpoints006Row106Checked : (checkEndpointRow trans circles) endpoints006Row106 = true := by decide +kernel

private def endpoints006Row107 : EndpointRow := ⟨⟨218775433244672, 52756480000000⟩, -492043039539900976493⟩
private theorem endpoints006Row107Checked : (checkEndpointRow trans circles) endpoints006Row107 = true := by decide +kernel

private def endpoints006Row108 : EndpointRow := ⟨⟨219026386034176, 53227520000000⟩, -492313151273745834600⟩
private theorem endpoints006Row108Checked : (checkEndpointRow trans circles) endpoints006Row108 = true := by decide +kernel

private def endpoints006Row109 : EndpointRow := ⟨⟨219277338823680, 53698560000000⟩, -492000413570288900583⟩
private theorem endpoints006Row109Checked : (checkEndpointRow trans circles) endpoints006Row109 = true := by decide +kernel

private def endpoints006Row110 : EndpointRow := ⟨⟨219779244402688, 54640640000000⟩, -491995698432886221646⟩
private theorem endpoints006Row110Checked : (checkEndpointRow trans circles) endpoints006Row110 = true := by decide +kernel

private def endpoints006Row111 : EndpointRow := ⟨⟨220281149981696, 55582720000000⟩, -491996709659192060704⟩
private theorem endpoints006Row111Checked : (checkEndpointRow trans circles) endpoints006Row111 = true := by decide +kernel

def endpoints006 : List EndpointRow := [endpoints006Row096, endpoints006Row097, endpoints006Row098, endpoints006Row099, endpoints006Row100, endpoints006Row101, endpoints006Row102, endpoints006Row103, endpoints006Row104, endpoints006Row105, endpoints006Row106, endpoints006Row107, endpoints006Row108, endpoints006Row109, endpoints006Row110, endpoints006Row111]

theorem endpoints006Checked : endpoints006.all (checkEndpointRow trans circles) = true := by
  simp only [endpoints006, List.all_cons, List.all_nil, endpoints006Row096Checked, endpoints006Row097Checked, endpoints006Row098Checked, endpoints006Row099Checked, endpoints006Row100Checked, endpoints006Row101Checked, endpoints006Row102Checked, endpoints006Row103Checked, endpoints006Row104Checked, endpoints006Row105Checked, endpoints006Row106Checked, endpoints006Row107Checked, endpoints006Row108Checked, endpoints006Row109Checked, endpoints006Row110Checked, endpoints006Row111Checked, Bool.true_and]

end OddZetaFour.G46.Certificate.Analytic.Stage1B.Full
