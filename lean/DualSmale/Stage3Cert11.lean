import DualSmale.PureKernel
import DualSmale.Stage3Cert11_0
import DualSmale.Stage3Cert11_1
import DualSmale.Stage3Cert11_2
import DualSmale.Stage3Cert11_3

namespace DualSmale

private def stage3Tree11_g0 : TwoVarTree := .splitX2 stage3Tree11_1 stage3Tree11_2
private theorem stage3_cert_11_g0 : checkTwoVarTree (704512) (593920) (229376) (151552) (245760) (897024) (229376) (151552) false stage3Tree11_g0 = true := combine_splitX2 (by decide) stage3_cert_11_1 stage3_cert_11_2
private def stage3Tree11_g1 : TwoVarTree := .splitX3 stage3Tree11_g0 stage3Tree11_3
private theorem stage3_cert_11_g1 : checkTwoVarTree (704512) (593920) (229376) (151552) (475136) (897024) (458752) (151552) false stage3Tree11_g1 = true := combine_splitX3 (by decide) stage3_cert_11_g0 stage3_cert_11_3
private def stage3Tree11_g2 : TwoVarTree := .splitX2 stage3Tree11_0 stage3Tree11_g1
private theorem stage3_cert_11_g2 : checkTwoVarTree (475136) (593920) (458752) (151552) (475136) (897024) (458752) (151552) false stage3Tree11_g2 = true := combine_splitX2 (by decide) stage3_cert_11_0 stage3_cert_11_g1
def stage3Tree11 : TwoVarTree := stage3Tree11_g2
theorem stage3_cert_11 : checkTwoVarTree (475136) (593920) (458752) (151552) (475136) (897024) (458752) (151552) false stage3Tree11 = true := stage3_cert_11_g2

end DualSmale
