import LocalAlgebraRank.Jsk.D33_0
import LocalAlgebraRank.Jsk.D33_1
import LocalAlgebraRank.Jsk.D33_2
import LocalAlgebraRank.Jsk.D33_3
import LocalAlgebraRank.Jsk.D33_4
import LocalAlgebraRank.Jsk.D33_5
import LocalAlgebraRank.Jsk.D33_6
import LocalAlgebraRank.Jsk.D33_7

/-!
# `LocalAlgebraRank.Jsk.D33`

Part of the LocalAlgebraRank package.
-/

set_option genInjectivity false
set_option genCtorIdx false

namespace LocalAlgebraRank.Jsk.C33

noncomputable def certs33 : List (Nat × Nat × PCert) := [
  (0, 1, cert_0_1),
  (1, 0, cert_1_0),
  (1, 1, cert_1_1),
  (1, 2, cert_1_2),
  (1, 3, cert_1_3),
  (1, 4, cert_1_4),
  (1, 5, cert_1_5),
  (1, 6, cert_1_6),
  (1, 7, cert_1_7),
  (1, 8, cert_1_8),
  (1, 9, cert_1_9),
  (1, 10, cert_1_10),
  (1, 11, cert_1_11),
  (1, 12, cert_1_12),
  (1, 13, cert_1_13),
  (1, 14, cert_1_14),
  (1, 15, cert_1_15),
  (1, 16, cert_1_16),
  (1, 17, cert_1_17),
  (1, 18, cert_1_18),
  (1, 19, cert_1_19),
  (1, 20, cert_1_20),
  (1, 21, cert_1_21),
  (1, 22, cert_1_22),
  (1, 23, cert_1_23),
  (1, 24, cert_1_24),
  (1, 25, cert_1_25),
  (1, 26, cert_1_26),
  (1, 27, cert_1_27),
  (1, 28, cert_1_28),
  (1, 29, cert_1_29),
  (1, 30, cert_1_30),
  (1, 31, cert_1_31),
  (1, 32, cert_1_32),
  (1, 33, cert_1_33),
  (1, 34, cert_1_34),
  (1, 35, cert_1_35),
  (1, 36, cert_1_36),
  (1, 37, cert_1_37),
  (1, 38, cert_1_38),
  (1, 39, cert_1_39),
  (1, 40, cert_1_40),
  (1, 41, cert_1_41),
  (1, 42, cert_1_42),
  (1, 43, cert_1_43),
  (1, 44, cert_1_44),
  (1, 45, cert_1_45),
  (1, 46, cert_1_46),
  (1, 47, cert_1_47),
  (1, 48, cert_1_48),
  (1, 49, cert_1_49),
  (1, 50, cert_1_50),
  (1, 51, cert_1_51),
  (1, 52, cert_1_52),
  (1, 53, cert_1_53),
  (1, 54, cert_1_54),
  (1, 55, cert_1_55),
  (1, 56, cert_1_56),
  (1, 57, cert_1_57),
  (1, 58, cert_1_58),
  (1, 59, cert_1_59),
  (1, 60, cert_1_60),
  (1, 61, cert_1_61),
  (1, 62, cert_1_62),
  (1, 63, cert_1_63),
  (2, 3, cert_2_3),
  (4, 5, cert_4_5),
  (6, 7, cert_6_7),
  (8, 9, cert_8_9),
  (10, 11, cert_10_11),
  (12, 13, cert_12_13),
  (14, 15, cert_14_15),
  (16, 17, cert_16_17),
  (18, 19, cert_18_19),
  (20, 21, cert_20_21),
  (22, 23, cert_22_23),
  (24, 25, cert_24_25),
  (26, 27, cert_26_27),
  (28, 29, cert_28_29),
  (30, 31, cert_30_31),
  (32, 33, cert_32_33),
  (34, 35, cert_34_35),
  (36, 37, cert_36_37),
  (38, 39, cert_38_39),
  (40, 41, cert_40_41),
  (42, 43, cert_42_43),
  (44, 45, cert_44_45),
  (46, 47, cert_46_47),
  (48, 49, cert_48_49),
  (50, 51, cert_50_51),
  (52, 53, cert_52_53),
  (54, 55, cert_54_55),
  (56, 57, cert_56_57),
  (58, 59, cert_58_59),
  (60, 61, cert_60_61),
  (62, 63, cert_62_63)]

theorem certs33_ok : allCerts certs33 = true :=
  allCerts_cons ok_0_1 <| allCerts_cons ok_1_0 <| allCerts_cons ok_1_1 <| allCerts_cons ok_1_2 <| allCerts_cons ok_1_3 <| allCerts_cons ok_1_4 <| allCerts_cons ok_1_5 <| allCerts_cons ok_1_6 <| allCerts_cons ok_1_7 <| allCerts_cons ok_1_8 <| allCerts_cons ok_1_9 <| allCerts_cons ok_1_10 <| allCerts_cons ok_1_11 <| allCerts_cons ok_1_12 <| allCerts_cons ok_1_13 <| allCerts_cons ok_1_14 <| allCerts_cons ok_1_15 <| allCerts_cons ok_1_16 <| allCerts_cons ok_1_17 <| allCerts_cons ok_1_18 <| allCerts_cons ok_1_19 <| allCerts_cons ok_1_20 <| allCerts_cons ok_1_21 <| allCerts_cons ok_1_22 <| allCerts_cons ok_1_23 <| allCerts_cons ok_1_24 <| allCerts_cons ok_1_25 <| allCerts_cons ok_1_26 <| allCerts_cons ok_1_27 <| allCerts_cons ok_1_28 <| allCerts_cons ok_1_29 <| allCerts_cons ok_1_30 <| allCerts_cons ok_1_31 <| allCerts_cons ok_1_32 <| allCerts_cons ok_1_33 <| allCerts_cons ok_1_34 <| allCerts_cons ok_1_35 <| allCerts_cons ok_1_36 <| allCerts_cons ok_1_37 <| allCerts_cons ok_1_38 <| allCerts_cons ok_1_39 <| allCerts_cons ok_1_40 <| allCerts_cons ok_1_41 <| allCerts_cons ok_1_42 <| allCerts_cons ok_1_43 <| allCerts_cons ok_1_44 <| allCerts_cons ok_1_45 <| allCerts_cons ok_1_46 <| allCerts_cons ok_1_47 <| allCerts_cons ok_1_48 <| allCerts_cons ok_1_49 <| allCerts_cons ok_1_50 <| allCerts_cons ok_1_51 <| allCerts_cons ok_1_52 <| allCerts_cons ok_1_53 <| allCerts_cons ok_1_54 <| allCerts_cons ok_1_55 <| allCerts_cons ok_1_56 <| allCerts_cons ok_1_57 <| allCerts_cons ok_1_58 <| allCerts_cons ok_1_59 <| allCerts_cons ok_1_60 <| allCerts_cons ok_1_61 <| allCerts_cons ok_1_62 <| allCerts_cons ok_1_63 <| allCerts_cons ok_2_3 <| allCerts_cons ok_4_5 <| allCerts_cons ok_6_7 <| allCerts_cons ok_8_9 <| allCerts_cons ok_10_11 <| allCerts_cons ok_12_13 <| allCerts_cons ok_14_15 <| allCerts_cons ok_16_17 <| allCerts_cons ok_18_19 <| allCerts_cons ok_20_21 <| allCerts_cons ok_22_23 <| allCerts_cons ok_24_25 <| allCerts_cons ok_26_27 <| allCerts_cons ok_28_29 <| allCerts_cons ok_30_31 <| allCerts_cons ok_32_33 <| allCerts_cons ok_34_35 <| allCerts_cons ok_36_37 <| allCerts_cons ok_38_39 <| allCerts_cons ok_40_41 <| allCerts_cons ok_42_43 <| allCerts_cons ok_44_45 <| allCerts_cons ok_46_47 <| allCerts_cons ok_48_49 <| allCerts_cons ok_50_51 <| allCerts_cons ok_52_53 <| allCerts_cons ok_54_55 <| allCerts_cons ok_56_57 <| allCerts_cons ok_58_59 <| allCerts_cons ok_60_61 <| allCerts_cons ok_62_63 <| allCerts_nil

end LocalAlgebraRank.Jsk.C33
