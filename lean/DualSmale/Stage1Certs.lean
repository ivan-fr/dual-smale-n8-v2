import DualSmale.PureKernel

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace DualSmale

theorem stage0Box_cert : checkStage0Box = true := by decide +kernel
theorem stage0A1_cert : checkStage0A1 = true := by decide +kernel
theorem stage1b_cert : checkStage1b = true := by decide +kernel

def doubleCritTree : Box2DTree := (.splitX (.leaf 1) (.leaf 3))
theorem doubleCrit_cert : checkDoubleCritTree 16384 745472 917504 303104 doubleCritTree = true := by decide +kernel

private def s1c_t0 : Stage1cTree := (.splitY (.leaf 3) (.leaf 4))
private theorem s1c_c0 : checkStage1cTree (-917504) (262144) (131072) (262144) s1c_t0 = true := by decide +kernel
private def s1c_t1 : Stage1cTree := (.splitY (.leaf 3) (.splitX (.splitY (.leaf 3) (.splitX (.leaf 4) (.leaf 4))) (.splitY (.leaf 3) (.splitX (.splitY (.leaf 3) .inCplus) (.splitY (.leaf 3) .inCplus)))))
private theorem s1c_c1 : checkStage1cTree (-655360) (262144) (131072) (262144) s1c_t1 = true := by decide +kernel
private def s1c_t2 : Stage1cTree := .splitX s1c_t0 s1c_t1
private theorem s1c_c2 : checkStage1cTree (-786432) (262144) (262144) (262144) s1c_t2 = true := combine_s1c_splitX (by decide) s1c_c0 s1c_c1
private def s1c_t3 : Stage1cTree := (.splitX (.splitY (.splitX .outDisk (.splitY (.splitX (.splitY (.splitX (.splitY (.leaf 3) (.splitX .outDisk (.splitY (.leaf 4) .outDisk))) (.splitY (.leaf 3) (.splitX (.splitY (.leaf 4) .inCplus) .inCplus))) (.splitX .outDisk .inCplus)) (.splitY (.splitX (.splitY (.leaf 4) .inCplus) .inCplus) .inCplus)) (.splitX .outDisk .inCplus))) .outDisk) .inCplus)
private theorem s1c_c3 : checkStage1cTree (-786432) (786432) (262144) (262144) s1c_t3 = true := by decide +kernel
private def s1c_t4 : Stage1cTree := .splitY s1c_t2 s1c_t3
private theorem s1c_c4 : checkStage1cTree (-786432) (524288) (262144) (524288) s1c_t4 = true := combine_s1c_splitY (by decide) s1c_c2 s1c_c3
private def s1c_t5 : Stage1cTree := (.splitY (.leaf 3) (.splitX (.splitY (.leaf 3) (.splitX (.splitY (.leaf 3) .inCplus) (.splitY (.leaf 3) .inCplus))) (.splitY (.leaf 3) (.splitX (.splitY (.leaf 4) .inCplus) (.splitY (.leaf 4) .inCplus)))))
private theorem s1c_c5 : checkStage1cTree (-393216) (262144) (131072) (262144) s1c_t5 = true := by decide +kernel
private def s1c_t6 : Stage1cTree := (.leaf 3)
private theorem s1c_c6 : checkStage1cTree (-131072) (131072) (131072) (131072) s1c_t6 = true := by decide +kernel
private def s1c_t7 : Stage1cTree := (.splitY (.leaf 3) (.splitX (.splitY (.leaf 4) .inCplus) (.splitY (.splitX (.leaf 4) (.splitY (.leaf 3) (.leaf 4))) .inCplus)))
private theorem s1c_c7 : checkStage1cTree (-196608) (393216) (65536) (131072) s1c_t7 = true := by decide +kernel
private def s1c_t8 : Stage1cTree := (.leaf 3)
private theorem s1c_c8 : checkStage1cTree (-65536) (327680) (65536) (65536) s1c_t8 = true := by decide +kernel
private def s1c_t9 : Stage1cTree := (.splitY (.splitX (.splitY (.leaf 3) (.splitX (.leaf 4) (.leaf 4))) (.splitY (.leaf 3) (.splitX (.splitY (.leaf 3) .inCplus) (.splitY (.leaf 3) .inCplus)))) .inCplus)
private theorem s1c_c9 : checkStage1cTree (-98304) (458752) (32768) (65536) s1c_t9 = true := by decide +kernel
private def s1c_t10 : Stage1cTree := (.splitY (.splitX (.splitY (.leaf 3) (.splitX (.splitY (.leaf 3) .inCplus) (.splitY (.leaf 3) .inCplus))) (.splitY (.leaf 3) (.splitX (.splitY (.leaf 3) .inCplus) (.splitY (.leaf 3) .inCplus)))) .inCplus)
private theorem s1c_c10 : checkStage1cTree (-32768) (458752) (32768) (65536) s1c_t10 = true := by decide +kernel
private def s1c_t11 : Stage1cTree := .splitX s1c_t9 s1c_t10
private theorem s1c_c11 : checkStage1cTree (-65536) (458752) (65536) (65536) s1c_t11 = true := combine_s1c_splitX (by decide) s1c_c9 s1c_c10
private def s1c_t12 : Stage1cTree := .splitY s1c_t8 s1c_t11
private theorem s1c_c12 : checkStage1cTree (-65536) (393216) (65536) (131072) s1c_t12 = true := combine_s1c_splitY (by decide) s1c_c8 s1c_c11
private def s1c_t13 : Stage1cTree := .splitX s1c_t7 s1c_t12
private theorem s1c_c13 : checkStage1cTree (-131072) (393216) (131072) (131072) s1c_t13 = true := combine_s1c_splitX (by decide) s1c_c7 s1c_c12
private def s1c_t14 : Stage1cTree := .splitY s1c_t6 s1c_t13
private theorem s1c_c14 : checkStage1cTree (-131072) (262144) (131072) (262144) s1c_t14 = true := combine_s1c_splitY (by decide) s1c_c6 s1c_c13
private def s1c_t15 : Stage1cTree := .splitX s1c_t5 s1c_t14
private theorem s1c_c15 : checkStage1cTree (-262144) (262144) (262144) (262144) s1c_t15 = true := combine_s1c_splitX (by decide) s1c_c5 s1c_c14
private def s1c_t16 : Stage1cTree := .inCplus
private theorem s1c_c16 : checkStage1cTree (-262144) (786432) (262144) (262144) s1c_t16 = true := by decide +kernel
private def s1c_t17 : Stage1cTree := .splitY s1c_t15 s1c_t16
private theorem s1c_c17 : checkStage1cTree (-262144) (524288) (262144) (524288) s1c_t17 = true := combine_s1c_splitY (by decide) s1c_c15 s1c_c16
private def s1c_t18 : Stage1cTree := .splitX s1c_t4 s1c_t17
private theorem s1c_c18 : checkStage1cTree (-524288) (524288) (524288) (524288) s1c_t18 = true := combine_s1c_splitX (by decide) s1c_c4 s1c_c17
private def s1c_t19 : Stage1cTree := (.leaf 2)
private theorem s1c_c19 : checkStage1cTree (131072) (131072) (131072) (131072) s1c_t19 = true := by decide +kernel
private def s1c_t20 : Stage1cTree := (.leaf 3)
private theorem s1c_c20 : checkStage1cTree (65536) (327680) (65536) (65536) s1c_t20 = true := by decide +kernel
private def s1c_t21 : Stage1cTree := (.splitY (.splitX (.splitY (.leaf 3) (.splitX (.splitY (.leaf 3) .inCplus) (.splitY (.leaf 3) .inCplus))) (.splitY (.leaf 3) (.splitX (.splitY (.leaf 3) .inCplus) (.splitY (.leaf 3) .inCplus)))) .inCplus)
private theorem s1c_c21 : checkStage1cTree (32768) (458752) (32768) (65536) s1c_t21 = true := by decide +kernel
private def s1c_t22 : Stage1cTree := (.splitY (.splitX (.splitY (.leaf 3) (.splitX (.splitY (.leaf 3) .inCplus) (.splitY (.leaf 3) .inCplus))) (.splitY (.leaf 3) (.splitX (.splitY (.leaf 3) .inCplus) (.splitY (.leaf 3) .inCplus)))) .inCplus)
private theorem s1c_c22 : checkStage1cTree (98304) (458752) (32768) (65536) s1c_t22 = true := by decide +kernel
private def s1c_t23 : Stage1cTree := .splitX s1c_t21 s1c_t22
private theorem s1c_c23 : checkStage1cTree (65536) (458752) (65536) (65536) s1c_t23 = true := combine_s1c_splitX (by decide) s1c_c21 s1c_c22
private def s1c_t24 : Stage1cTree := .splitY s1c_t20 s1c_t23
private theorem s1c_c24 : checkStage1cTree (65536) (393216) (65536) (131072) s1c_t24 = true := combine_s1c_splitY (by decide) s1c_c20 s1c_c23
private def s1c_t25 : Stage1cTree := (.leaf 3)
private theorem s1c_c25 : checkStage1cTree (196608) (327680) (65536) (65536) s1c_t25 = true := by decide +kernel
private def s1c_t26 : Stage1cTree := (.splitY (.splitX (.splitY (.leaf 3) (.splitX (.splitY (.leaf 3) .inCplus) (.splitY (.leaf 3) .inCplus))) (.splitY (.leaf 3) (.splitX (.splitY (.leaf 3) .inCplus) (.splitY (.leaf 3) .inCplus)))) .inCplus)
private theorem s1c_c26 : checkStage1cTree (163840) (458752) (32768) (65536) s1c_t26 = true := by decide +kernel
private def s1c_t27 : Stage1cTree := (.splitY (.splitX (.splitY (.leaf 3) (.splitX (.splitY (.leaf 3) .inCplus) (.splitY (.leaf 3) .inCplus))) (.splitY (.leaf 3) (.splitX (.splitY (.leaf 3) .inCplus) (.splitY (.leaf 3) .inCplus)))) .inCplus)
private theorem s1c_c27 : checkStage1cTree (229376) (458752) (32768) (65536) s1c_t27 = true := by decide +kernel
private def s1c_t28 : Stage1cTree := .splitX s1c_t26 s1c_t27
private theorem s1c_c28 : checkStage1cTree (196608) (458752) (65536) (65536) s1c_t28 = true := combine_s1c_splitX (by decide) s1c_c26 s1c_c27
private def s1c_t29 : Stage1cTree := .splitY s1c_t25 s1c_t28
private theorem s1c_c29 : checkStage1cTree (196608) (393216) (65536) (131072) s1c_t29 = true := combine_s1c_splitY (by decide) s1c_c25 s1c_c28
private def s1c_t30 : Stage1cTree := .splitX s1c_t24 s1c_t29
private theorem s1c_c30 : checkStage1cTree (131072) (393216) (131072) (131072) s1c_t30 = true := combine_s1c_splitX (by decide) s1c_c24 s1c_c29
private def s1c_t31 : Stage1cTree := .splitY s1c_t19 s1c_t30
private theorem s1c_c31 : checkStage1cTree (131072) (262144) (131072) (262144) s1c_t31 = true := combine_s1c_splitY (by decide) s1c_c19 s1c_c30
private def s1c_t32 : Stage1cTree := (.leaf 2)
private theorem s1c_c32 : checkStage1cTree (393216) (131072) (131072) (131072) s1c_t32 = true := by decide +kernel
private def s1c_t33 : Stage1cTree := (.leaf 3)
private theorem s1c_c33 : checkStage1cTree (327680) (327680) (65536) (65536) s1c_t33 = true := by decide +kernel
private def s1c_t34 : Stage1cTree := (.splitY (.splitX (.splitY (.leaf 3) (.splitX (.splitY (.leaf 3) .inCplus) (.splitY (.leaf 3) .inCplus))) (.splitY (.leaf 3) (.splitX (.splitY (.leaf 3) .inCplus) (.splitY (.leaf 3) .inCplus)))) .inCplus)
private theorem s1c_c34 : checkStage1cTree (294912) (458752) (32768) (65536) s1c_t34 = true := by decide +kernel
private def s1c_t35 : Stage1cTree := (.splitY (.splitX (.splitY (.leaf 3) (.splitX (.splitY (.leaf 3) .inCplus) (.splitY (.leaf 3) .inCplus))) (.splitY (.leaf 3) (.splitX (.splitY (.leaf 3) .inCplus) (.splitY (.leaf 3) .inCplus)))) .inCplus)
private theorem s1c_c35 : checkStage1cTree (360448) (458752) (32768) (65536) s1c_t35 = true := by decide +kernel
private def s1c_t36 : Stage1cTree := .splitX s1c_t34 s1c_t35
private theorem s1c_c36 : checkStage1cTree (327680) (458752) (65536) (65536) s1c_t36 = true := combine_s1c_splitX (by decide) s1c_c34 s1c_c35
private def s1c_t37 : Stage1cTree := .splitY s1c_t33 s1c_t36
private theorem s1c_c37 : checkStage1cTree (327680) (393216) (65536) (131072) s1c_t37 = true := combine_s1c_splitY (by decide) s1c_c33 s1c_c36
private def s1c_t38 : Stage1cTree := (.splitY (.leaf 3) (.splitX (.splitY (.splitX (.splitY (.leaf 3) (.leaf 4)) (.leaf 4)) .inCplus) (.splitY (.leaf 4) .inCplus)))
private theorem s1c_c38 : checkStage1cTree (458752) (393216) (65536) (131072) s1c_t38 = true := by decide +kernel
private def s1c_t39 : Stage1cTree := .splitX s1c_t37 s1c_t38
private theorem s1c_c39 : checkStage1cTree (393216) (393216) (131072) (131072) s1c_t39 = true := combine_s1c_splitX (by decide) s1c_c37 s1c_c38
private def s1c_t40 : Stage1cTree := .splitY s1c_t32 s1c_t39
private theorem s1c_c40 : checkStage1cTree (393216) (262144) (131072) (262144) s1c_t40 = true := combine_s1c_splitY (by decide) s1c_c32 s1c_c39
private def s1c_t41 : Stage1cTree := .splitX s1c_t31 s1c_t40
private theorem s1c_c41 : checkStage1cTree (262144) (262144) (262144) (262144) s1c_t41 = true := combine_s1c_splitX (by decide) s1c_c31 s1c_c40
private def s1c_t42 : Stage1cTree := .inCplus
private theorem s1c_c42 : checkStage1cTree (262144) (786432) (262144) (262144) s1c_t42 = true := by decide +kernel
private def s1c_t43 : Stage1cTree := .splitY s1c_t41 s1c_t42
private theorem s1c_c43 : checkStage1cTree (262144) (524288) (262144) (524288) s1c_t43 = true := combine_s1c_splitY (by decide) s1c_c41 s1c_c42
private def s1c_t44 : Stage1cTree := (.splitY (.leaf 2) (.splitX (.splitY (.leaf 3) (.splitX (.splitY (.leaf 3) .inCplus) (.splitY (.leaf 3) .inCplus))) (.splitY (.leaf 2) (.splitX (.splitY (.leaf 3) .inCplus) (.splitY (.leaf 3) .inCplus)))))
private theorem s1c_c44 : checkStage1cTree (655360) (262144) (131072) (262144) s1c_t44 = true := by decide +kernel
private def s1c_t45 : Stage1cTree := (.leaf 2)
private theorem s1c_c45 : checkStage1cTree (851968) (131072) (65536) (131072) s1c_t45 = true := by decide +kernel
private def s1c_t46 : Stage1cTree := (.leaf 2)
private theorem s1c_c46 : checkStage1cTree (950272) (65536) (32768) (65536) s1c_t46 = true := by decide +kernel
private def s1c_t47 : Stage1cTree := (.leaf 2)
private theorem s1c_c47 : checkStage1cTree (999424) (32768) (16384) (32768) s1c_t47 = true := by decide +kernel
private def s1c_t48 : Stage1cTree := .inBall
private theorem s1c_c48 : checkStage1cTree (1032192) (16384) (16384) (16384) s1c_t48 = true := by decide +kernel
private def s1c_t49 : Stage1cTree := (.leaf 3)
private theorem s1c_c49 : checkStage1cTree (1024000) (49152) (8192) (16384) s1c_t49 = true := by decide +kernel
private def s1c_t50 : Stage1cTree := .inBall
private theorem s1c_c50 : checkStage1cTree (1040384) (40960) (8192) (8192) s1c_t50 = true := by decide +kernel
private def s1c_t51 : Stage1cTree := (.leaf 3)
private theorem s1c_c51 : checkStage1cTree (1036288) (57344) (4096) (8192) s1c_t51 = true := by decide +kernel
private def s1c_t52 : Stage1cTree := (.leaf 3)
private theorem s1c_c52 : checkStage1cTree (1042432) (53248) (2048) (4096) s1c_t52 = true := by decide +kernel
private def s1c_t53 : Stage1cTree := (.splitX (.leaf 4) (.splitY .inBall (.splitX (.leaf 4) .outDisk)))
private theorem s1c_c53 : checkStage1cTree (1046528) (51200) (2048) (2048) s1c_t53 = true := by decide +kernel
private def s1c_t54 : Stage1cTree := (.splitX (.leaf 4) (.splitY (.splitX (.leaf 4) .outDisk) (.splitX (.leaf 4) .outDisk)))
private theorem s1c_c54 : checkStage1cTree (1046528) (55296) (2048) (2048) s1c_t54 = true := by decide +kernel
private def s1c_t55 : Stage1cTree := .splitY s1c_t53 s1c_t54
private theorem s1c_c55 : checkStage1cTree (1046528) (53248) (2048) (4096) s1c_t55 = true := combine_s1c_splitY (by decide) s1c_c53 s1c_c54
private def s1c_t56 : Stage1cTree := .splitX s1c_t52 s1c_t55
private theorem s1c_c56 : checkStage1cTree (1044480) (53248) (4096) (4096) s1c_t56 = true := combine_s1c_splitX (by decide) s1c_c52 s1c_c55
private def s1c_t57 : Stage1cTree := (.leaf 3)
private theorem s1c_c57 : checkStage1cTree (1042432) (61440) (2048) (4096) s1c_t57 = true := by decide +kernel
private def s1c_t58 : Stage1cTree := (.splitX (.leaf 4) (.splitY (.splitX (.leaf 4) .outDisk) (.splitX (.splitY (.leaf 4) (.leaf 4)) .outDisk)))
private theorem s1c_c58 : checkStage1cTree (1046528) (59392) (2048) (2048) s1c_t58 = true := by decide +kernel
private def s1c_t59 : Stage1cTree := (.leaf 4)
private theorem s1c_c59 : checkStage1cTree (1045504) (63488) (1024) (2048) s1c_t59 = true := by decide +kernel
private def s1c_t60 : Stage1cTree := (.splitY (.splitX (.splitY (.splitX (.leaf 4) .outDisk) (.splitX (.leaf 4) .outDisk)) .outDisk) (.splitX (.splitY (.splitX (.leaf 4) .outDisk) (.splitX (.leaf 4) .outDisk)) .outDisk))
private theorem s1c_c60 : checkStage1cTree (1047552) (63488) (1024) (2048) s1c_t60 = true := by decide +kernel
private def s1c_t61 : Stage1cTree := .splitX s1c_t59 s1c_t60
private theorem s1c_c61 : checkStage1cTree (1046528) (63488) (2048) (2048) s1c_t61 = true := combine_s1c_splitX (by decide) s1c_c59 s1c_c60
private def s1c_t62 : Stage1cTree := .splitY s1c_t58 s1c_t61
private theorem s1c_c62 : checkStage1cTree (1046528) (61440) (2048) (4096) s1c_t62 = true := combine_s1c_splitY (by decide) s1c_c58 s1c_c61
private def s1c_t63 : Stage1cTree := .splitX s1c_t57 s1c_t62
private theorem s1c_c63 : checkStage1cTree (1044480) (61440) (4096) (4096) s1c_t63 = true := combine_s1c_splitX (by decide) s1c_c57 s1c_c62
private def s1c_t64 : Stage1cTree := .splitY s1c_t56 s1c_t63
private theorem s1c_c64 : checkStage1cTree (1044480) (57344) (4096) (8192) s1c_t64 = true := combine_s1c_splitY (by decide) s1c_c56 s1c_c63
private def s1c_t65 : Stage1cTree := .splitX s1c_t51 s1c_t64
private theorem s1c_c65 : checkStage1cTree (1040384) (57344) (8192) (8192) s1c_t65 = true := combine_s1c_splitX (by decide) s1c_c51 s1c_c64
private def s1c_t66 : Stage1cTree := .splitY s1c_t50 s1c_t65
private theorem s1c_c66 : checkStage1cTree (1040384) (49152) (8192) (16384) s1c_t66 = true := combine_s1c_splitY (by decide) s1c_c50 s1c_c65
private def s1c_t67 : Stage1cTree := .splitX s1c_t49 s1c_t66
private theorem s1c_c67 : checkStage1cTree (1032192) (49152) (16384) (16384) s1c_t67 = true := combine_s1c_splitX (by decide) s1c_c49 s1c_c66
private def s1c_t68 : Stage1cTree := .splitY s1c_t48 s1c_t67
private theorem s1c_c68 : checkStage1cTree (1032192) (32768) (16384) (32768) s1c_t68 = true := combine_s1c_splitY (by decide) s1c_c48 s1c_c67
private def s1c_t69 : Stage1cTree := .splitX s1c_t47 s1c_t68
private theorem s1c_c69 : checkStage1cTree (1015808) (32768) (32768) (32768) s1c_t69 = true := combine_s1c_splitX (by decide) s1c_c47 s1c_c68
private def s1c_t70 : Stage1cTree := (.leaf 3)
private theorem s1c_c70 : checkStage1cTree (999424) (98304) (16384) (32768) s1c_t70 = true := by decide +kernel
private def s1c_t71 : Stage1cTree := (.leaf 3)
private theorem s1c_c71 : checkStage1cTree (1024000) (81920) (8192) (16384) s1c_t71 = true := by decide +kernel
private def s1c_t72 : Stage1cTree := (.leaf 3)
private theorem s1c_c72 : checkStage1cTree (1036288) (73728) (4096) (8192) s1c_t72 = true := by decide +kernel
private def s1c_t73 : Stage1cTree := (.splitX (.leaf 3) (.splitY (.splitX (.leaf 4) .outDisk) (.splitX (.leaf 4) .outDisk)))
private theorem s1c_c73 : checkStage1cTree (1044480) (69632) (4096) (4096) s1c_t73 = true := by decide +kernel
private def s1c_t74 : Stage1cTree := (.splitX (.leaf 3) (.splitY (.splitX (.leaf 4) .outDisk) (.splitX (.leaf 4) .outDisk)))
private theorem s1c_c74 : checkStage1cTree (1044480) (77824) (4096) (4096) s1c_t74 = true := by decide +kernel
private def s1c_t75 : Stage1cTree := .splitY s1c_t73 s1c_t74
private theorem s1c_c75 : checkStage1cTree (1044480) (73728) (4096) (8192) s1c_t75 = true := combine_s1c_splitY (by decide) s1c_c73 s1c_c74
private def s1c_t76 : Stage1cTree := .splitX s1c_t72 s1c_t75
private theorem s1c_c76 : checkStage1cTree (1040384) (73728) (8192) (8192) s1c_t76 = true := combine_s1c_splitX (by decide) s1c_c72 s1c_c75
private def s1c_t77 : Stage1cTree := (.splitX (.leaf 3) (.splitY (.splitX (.leaf 3) (.splitY (.splitX (.leaf 4) .outDisk) (.splitX (.leaf 4) .outDisk))) (.splitX (.leaf 3) (.splitY (.splitX (.leaf 4) .outDisk) .outDisk))))
private theorem s1c_c77 : checkStage1cTree (1040384) (90112) (8192) (8192) s1c_t77 = true := by decide +kernel
private def s1c_t78 : Stage1cTree := .splitY s1c_t76 s1c_t77
private theorem s1c_c78 : checkStage1cTree (1040384) (81920) (8192) (16384) s1c_t78 = true := combine_s1c_splitY (by decide) s1c_c76 s1c_c77
private def s1c_t79 : Stage1cTree := .splitX s1c_t71 s1c_t78
private theorem s1c_c79 : checkStage1cTree (1032192) (81920) (16384) (16384) s1c_t79 = true := combine_s1c_splitX (by decide) s1c_c71 s1c_c78
private def s1c_t80 : Stage1cTree := (.leaf 3)
private theorem s1c_c80 : checkStage1cTree (1024000) (114688) (8192) (16384) s1c_t80 = true := by decide +kernel
private def s1c_t81 : Stage1cTree := (.splitY (.splitX (.leaf 3) (.splitY (.splitX (.leaf 3) .outDisk) (.splitX (.leaf 4) .outDisk))) (.splitX (.leaf 3) (.splitY (.splitX (.leaf 4) .outDisk) (.splitX (.leaf 4) .outDisk))))
private theorem s1c_c81 : checkStage1cTree (1040384) (114688) (8192) (16384) s1c_t81 = true := by decide +kernel
private def s1c_t82 : Stage1cTree := .splitX s1c_t80 s1c_t81
private theorem s1c_c82 : checkStage1cTree (1032192) (114688) (16384) (16384) s1c_t82 = true := combine_s1c_splitX (by decide) s1c_c80 s1c_c81
private def s1c_t83 : Stage1cTree := .splitY s1c_t79 s1c_t82
private theorem s1c_c83 : checkStage1cTree (1032192) (98304) (16384) (32768) s1c_t83 = true := combine_s1c_splitY (by decide) s1c_c79 s1c_c82
private def s1c_t84 : Stage1cTree := .splitX s1c_t70 s1c_t83
private theorem s1c_c84 : checkStage1cTree (1015808) (98304) (32768) (32768) s1c_t84 = true := combine_s1c_splitX (by decide) s1c_c70 s1c_c83
private def s1c_t85 : Stage1cTree := .splitY s1c_t69 s1c_t84
private theorem s1c_c85 : checkStage1cTree (1015808) (65536) (32768) (65536) s1c_t85 = true := combine_s1c_splitY (by decide) s1c_c69 s1c_c84
private def s1c_t86 : Stage1cTree := .splitX s1c_t46 s1c_t85
private theorem s1c_c86 : checkStage1cTree (983040) (65536) (65536) (65536) s1c_t86 = true := combine_s1c_splitX (by decide) s1c_c46 s1c_c85
private def s1c_t87 : Stage1cTree := (.leaf 2)
private theorem s1c_c87 : checkStage1cTree (950272) (196608) (32768) (65536) s1c_t87 = true := by decide +kernel
private def s1c_t88 : Stage1cTree := (.splitX (.leaf 3) (.splitY (.splitX (.leaf 3) (.splitY (.splitX (.leaf 3) .outDisk) (.splitX (.leaf 3) .outDisk))) (.splitX (.leaf 3) (.splitY (.splitX (.leaf 4) .outDisk) (.splitX (.leaf 4) .outDisk)))))
private theorem s1c_c88 : checkStage1cTree (1015808) (163840) (32768) (32768) s1c_t88 = true := by decide +kernel
private def s1c_t89 : Stage1cTree := (.splitX (.leaf 3) (.splitY (.splitX (.leaf 3) .outDisk) (.splitX (.leaf 3) .outDisk)))
private theorem s1c_c89 : checkStage1cTree (1015808) (229376) (32768) (32768) s1c_t89 = true := by decide +kernel
private def s1c_t90 : Stage1cTree := .splitY s1c_t88 s1c_t89
private theorem s1c_c90 : checkStage1cTree (1015808) (196608) (32768) (65536) s1c_t90 = true := combine_s1c_splitY (by decide) s1c_c88 s1c_c89
private def s1c_t91 : Stage1cTree := .splitX s1c_t87 s1c_t90
private theorem s1c_c91 : checkStage1cTree (983040) (196608) (65536) (65536) s1c_t91 = true := combine_s1c_splitX (by decide) s1c_c87 s1c_c90
private def s1c_t92 : Stage1cTree := .splitY s1c_t86 s1c_t91
private theorem s1c_c92 : checkStage1cTree (983040) (131072) (65536) (131072) s1c_t92 = true := combine_s1c_splitY (by decide) s1c_c86 s1c_c91
private def s1c_t93 : Stage1cTree := .splitX s1c_t45 s1c_t92
private theorem s1c_c93 : checkStage1cTree (917504) (131072) (131072) (131072) s1c_t93 = true := combine_s1c_splitX (by decide) s1c_c45 s1c_c92
private def s1c_t94 : Stage1cTree := (.splitY (.leaf 2) (.splitX (.splitY (.leaf 2) .inCplus) (.splitY (.leaf 2) (.splitX (.splitY (.leaf 2) .inCplus) (.splitY (.leaf 2) (.splitX .inCplus (.splitY (.leaf 3) .inCplus)))))))
private theorem s1c_c94 : checkStage1cTree (851968) (393216) (65536) (131072) s1c_t94 = true := by decide +kernel
private def s1c_t95 : Stage1cTree := (.splitY (.splitX (.leaf 3) (.splitY (.splitX (.leaf 3) .outDisk) (.splitX (.leaf 4) .outDisk))) (.splitX (.splitY (.leaf 3) (.leaf 4)) .outDisk))
private theorem s1c_c95 : checkStage1cTree (983040) (393216) (65536) (131072) s1c_t95 = true := by decide +kernel
private def s1c_t96 : Stage1cTree := .splitX s1c_t94 s1c_t95
private theorem s1c_c96 : checkStage1cTree (917504) (393216) (131072) (131072) s1c_t96 = true := combine_s1c_splitX (by decide) s1c_c94 s1c_c95
private def s1c_t97 : Stage1cTree := .splitY s1c_t93 s1c_t96
private theorem s1c_c97 : checkStage1cTree (917504) (262144) (131072) (262144) s1c_t97 = true := combine_s1c_splitY (by decide) s1c_c93 s1c_c96
private def s1c_t98 : Stage1cTree := .splitX s1c_t44 s1c_t97
private theorem s1c_c98 : checkStage1cTree (786432) (262144) (262144) (262144) s1c_t98 = true := combine_s1c_splitX (by decide) s1c_c44 s1c_c97
private def s1c_t99 : Stage1cTree := (.splitX .inCplus (.splitY (.splitX .inCplus .outDisk) .outDisk))
private theorem s1c_c99 : checkStage1cTree (786432) (786432) (262144) (262144) s1c_t99 = true := by decide +kernel
private def s1c_t100 : Stage1cTree := .splitY s1c_t98 s1c_t99
private theorem s1c_c100 : checkStage1cTree (786432) (524288) (262144) (524288) s1c_t100 = true := combine_s1c_splitY (by decide) s1c_c98 s1c_c99
private def s1c_t101 : Stage1cTree := .splitX s1c_t43 s1c_t100
private theorem s1c_c101 : checkStage1cTree (524288) (524288) (524288) (524288) s1c_t101 = true := combine_s1c_splitX (by decide) s1c_c43 s1c_c100
private def s1c_t102 : Stage1cTree := .splitX s1c_t18 s1c_t101
private theorem s1c_c102 : checkStage1cTree (0) (524288) (1048576) (524288) s1c_t102 = true := combine_s1c_splitX (by decide) s1c_c18 s1c_c101
def stage1cTree : Stage1cTree := s1c_t102
theorem stage1c_cert : checkStage1cTree 0 524288 1048576 524288 stage1cTree = true := s1c_c102

end DualSmale
