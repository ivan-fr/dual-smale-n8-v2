import DualSmale.PureKernel

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace DualSmale

private def stage3Tree11_0_t0 : TwoVarTree := .r1bCut
private theorem stage3Tree11_0_c0 : checkTwoVarTree (245760) (593920) (229376) (151552) (475136) (897024) (458752) (151552) false stage3Tree11_0_t0 = true := by decide +kernel
def stage3Tree11_0 : TwoVarTree := stage3Tree11_0_t0
theorem stage3_cert_11_0 : checkTwoVarTree (245760) (593920) (229376) (151552) (475136) (897024) (458752) (151552) false stage3Tree11_0 = true := stage3Tree11_0_c0

end DualSmale
