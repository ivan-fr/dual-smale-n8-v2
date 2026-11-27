import DualSmale.PureKernel

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace DualSmale

private def stage3Tree14_0_t0 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨8,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitY2 .r1bCut (.splitY3 (.leaf ⟨8,0⟩ ⟨0,0⟩ ⟨0,0⟩ 0) (.leaf ⟨8,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)))) (.splitX3 (.leaf ⟨8,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitY2 (.splitY3 (.leaf ⟨8,0⟩ ⟨0,0⟩ ⟨0,0⟩ 0) (.leaf ⟨8,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitY3 (.leaf ⟨8,0⟩ ⟨0,0⟩ ⟨0,0⟩ 0) (.splitX2 (.leaf ⟨8,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨8,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))))))
private theorem stage3Tree14_0_c0 : checkTwoVarTree (245760) (897024) (229376) (151552) (245760) (593920) (229376) (151552) false stage3Tree14_0_t0 = true := by decide +kernel
def stage3Tree14_0 : TwoVarTree := stage3Tree14_0_t0
theorem stage3_cert_14_0 : checkTwoVarTree (245760) (897024) (229376) (151552) (245760) (593920) (229376) (151552) false stage3Tree14_0 = true := stage3Tree14_0_c0

end DualSmale
