import Research.CubefullCertificates.Block22
import Research.CubefullCertificates.Block23

namespace CubeCheck

open Certificate
set_option maxRecDepth 65536

private theorem row_leaf {c : ℕ} (h : bBlock color c 12 1 = true) : rowBlock 0 c = true := by
  change (false || bBlock color c 12 1) = true
  simp only [Bool.false_or, h]


private theorem a_1_1_10_1 : aBlock 1 1 10 1 = true := a_join (k := 9) (x := 1) a_1_1_9_1 a_1_1_9_513

private theorem a_1_1_10_1025 : aBlock 1 1 10 1025 = true := a_join (k := 9) (x := 1025) a_1_1_9_1025 a_1_1_9_1537

private theorem a_1_1_11_1 : aBlock 1 1 11 1 = true := a_join (k := 10) (x := 1) a_1_1_10_1 a_1_1_10_1025

private theorem a_1_1_10_2049 : aBlock 1 1 10 2049 = true := a_join (k := 9) (x := 2049) a_1_1_9_2049 a_1_1_9_2561

private theorem a_1_1_10_3073 : aBlock 1 1 10 3073 = true := a_join (k := 9) (x := 3073) a_1_1_9_3073 a_1_1_9_3585

private theorem a_1_1_11_2049 : aBlock 1 1 11 2049 = true := a_join (k := 10) (x := 2049) a_1_1_10_2049 a_1_1_10_3073

private theorem a_1_1_12_1 : aBlock 1 1 12 1 = true := a_join (k := 11) (x := 1) a_1_1_11_1 a_1_1_11_2049

private theorem a_1_1_10_4097 : aBlock 1 1 10 4097 = true := a_join (k := 9) (x := 4097) a_1_1_9_4097 a_1_1_9_4609

private theorem a_1_1_10_5121 : aBlock 1 1 10 5121 = true := a_join (k := 9) (x := 5121) a_1_1_9_5121 a_1_1_9_5633

private theorem a_1_1_11_4097 : aBlock 1 1 11 4097 = true := a_join (k := 10) (x := 4097) a_1_1_10_4097 a_1_1_10_5121

private theorem a_1_1_10_6145 : aBlock 1 1 10 6145 = true := a_join (k := 9) (x := 6145) a_1_1_9_6145 a_1_1_9_6657

private theorem a_1_1_10_7169 : aBlock 1 1 10 7169 = true := a_join (k := 9) (x := 7169) a_1_1_9_7169 a_1_1_9_7681

private theorem a_1_1_11_6145 : aBlock 1 1 11 6145 = true := a_join (k := 10) (x := 6145) a_1_1_10_6145 a_1_1_10_7169

private theorem a_1_1_12_4097 : aBlock 1 1 12 4097 = true := a_join (k := 11) (x := 4097) a_1_1_11_4097 a_1_1_11_6145

private theorem a_1_1_13_1 : aBlock 1 1 13 1 = true := a_join (k := 12) (x := 1) a_1_1_12_1 a_1_1_12_4097

private theorem a_1_1_10_8193 : aBlock 1 1 10 8193 = true := a_join (k := 9) (x := 8193) a_1_1_9_8193 a_1_1_9_8705

private theorem a_1_1_10_9217 : aBlock 1 1 10 9217 = true := a_join (k := 9) (x := 9217) a_1_1_9_9217 a_1_1_9_9729

private theorem a_1_1_11_8193 : aBlock 1 1 11 8193 = true := a_join (k := 10) (x := 8193) a_1_1_10_8193 a_1_1_10_9217

private theorem a_1_1_10_10241 : aBlock 1 1 10 10241 = true := a_join (k := 9) (x := 10241) a_1_1_9_10241 a_1_1_9_10753

private theorem a_1_1_10_11265 : aBlock 1 1 10 11265 = true := a_join (k := 9) (x := 11265) a_1_1_9_11265 a_1_1_9_11777

private theorem a_1_1_11_10241 : aBlock 1 1 11 10241 = true := a_join (k := 10) (x := 10241) a_1_1_10_10241 a_1_1_10_11265

private theorem a_1_1_12_8193 : aBlock 1 1 12 8193 = true := a_join (k := 11) (x := 8193) a_1_1_11_8193 a_1_1_11_10241

private theorem a_1_1_10_12289 : aBlock 1 1 10 12289 = true := a_join (k := 9) (x := 12289) a_1_1_9_12289 a_1_1_9_12801

private theorem a_1_1_10_13313 : aBlock 1 1 10 13313 = true := a_join (k := 9) (x := 13313) a_1_1_9_13313 a_1_1_9_13825

private theorem a_1_1_11_12289 : aBlock 1 1 11 12289 = true := a_join (k := 10) (x := 12289) a_1_1_10_12289 a_1_1_10_13313

private theorem a_1_1_10_14337 : aBlock 1 1 10 14337 = true := a_join (k := 9) (x := 14337) a_1_1_9_14337 a_1_1_9_14849

private theorem a_1_1_10_15361 : aBlock 1 1 10 15361 = true := a_join (k := 9) (x := 15361) a_1_1_9_15361 a_1_1_9_15873

private theorem a_1_1_11_14337 : aBlock 1 1 11 14337 = true := a_join (k := 10) (x := 14337) a_1_1_10_14337 a_1_1_10_15361

private theorem a_1_1_12_12289 : aBlock 1 1 12 12289 = true := a_join (k := 11) (x := 12289) a_1_1_11_12289 a_1_1_11_14337

private theorem a_1_1_13_8193 : aBlock 1 1 13 8193 = true := a_join (k := 12) (x := 8193) a_1_1_12_8193 a_1_1_12_12289

private theorem a_1_1_14_1 : aBlock 1 1 14 1 = true := a_join (k := 13) (x := 1) a_1_1_13_1 a_1_1_13_8193

private theorem a_1_1_10_16385 : aBlock 1 1 10 16385 = true := a_join (k := 9) (x := 16385) a_1_1_9_16385 a_1_1_9_16897

private theorem a_1_1_10_17409 : aBlock 1 1 10 17409 = true := a_join (k := 9) (x := 17409) a_1_1_9_17409 a_1_1_9_17921

private theorem a_1_1_11_16385 : aBlock 1 1 11 16385 = true := a_join (k := 10) (x := 16385) a_1_1_10_16385 a_1_1_10_17409

private theorem a_1_1_10_18433 : aBlock 1 1 10 18433 = true := a_join (k := 9) (x := 18433) a_1_1_9_18433 a_1_1_9_18945

private theorem a_1_1_10_19457 : aBlock 1 1 10 19457 = true := a_join (k := 9) (x := 19457) a_1_1_9_19457 a_1_1_9_19969

private theorem a_1_1_11_18433 : aBlock 1 1 11 18433 = true := a_join (k := 10) (x := 18433) a_1_1_10_18433 a_1_1_10_19457

private theorem a_1_1_12_16385 : aBlock 1 1 12 16385 = true := a_join (k := 11) (x := 16385) a_1_1_11_16385 a_1_1_11_18433

private theorem a_1_1_10_20481 : aBlock 1 1 10 20481 = true := a_join (k := 9) (x := 20481) a_1_1_9_20481 a_1_1_9_20993

private theorem a_1_1_10_21505 : aBlock 1 1 10 21505 = true := a_join (k := 9) (x := 21505) a_1_1_9_21505 a_1_1_9_22017

private theorem a_1_1_11_20481 : aBlock 1 1 11 20481 = true := a_join (k := 10) (x := 20481) a_1_1_10_20481 a_1_1_10_21505

private theorem a_1_1_10_22529 : aBlock 1 1 10 22529 = true := a_join (k := 9) (x := 22529) a_1_1_9_22529 a_1_1_9_23041

private theorem a_1_1_10_23553 : aBlock 1 1 10 23553 = true := a_join (k := 9) (x := 23553) a_1_1_9_23553 a_1_1_9_24065

private theorem a_1_1_11_22529 : aBlock 1 1 11 22529 = true := a_join (k := 10) (x := 22529) a_1_1_10_22529 a_1_1_10_23553

private theorem a_1_1_12_20481 : aBlock 1 1 12 20481 = true := a_join (k := 11) (x := 20481) a_1_1_11_20481 a_1_1_11_22529

private theorem a_1_1_13_16385 : aBlock 1 1 13 16385 = true := a_join (k := 12) (x := 16385) a_1_1_12_16385 a_1_1_12_20481

private theorem a_1_1_10_24577 : aBlock 1 1 10 24577 = true := a_join (k := 9) (x := 24577) a_1_1_9_24577 a_1_1_9_25089

private theorem a_1_1_10_25601 : aBlock 1 1 10 25601 = true := a_join (k := 9) (x := 25601) a_1_1_9_25601 a_1_1_9_26113

private theorem a_1_1_11_24577 : aBlock 1 1 11 24577 = true := a_join (k := 10) (x := 24577) a_1_1_10_24577 a_1_1_10_25601

private theorem a_1_1_10_26625 : aBlock 1 1 10 26625 = true := a_join (k := 9) (x := 26625) a_1_1_9_26625 a_1_1_9_27137

private theorem a_1_1_10_27649 : aBlock 1 1 10 27649 = true := a_join (k := 9) (x := 27649) a_1_1_9_27649 a_1_1_9_28161

private theorem a_1_1_11_26625 : aBlock 1 1 11 26625 = true := a_join (k := 10) (x := 26625) a_1_1_10_26625 a_1_1_10_27649

private theorem a_1_1_12_24577 : aBlock 1 1 12 24577 = true := a_join (k := 11) (x := 24577) a_1_1_11_24577 a_1_1_11_26625

private theorem a_1_1_10_28673 : aBlock 1 1 10 28673 = true := a_join (k := 9) (x := 28673) a_1_1_9_28673 a_1_1_9_29185

private theorem a_1_1_10_29697 : aBlock 1 1 10 29697 = true := a_join (k := 9) (x := 29697) a_1_1_9_29697 a_1_1_9_30209

private theorem a_1_1_11_28673 : aBlock 1 1 11 28673 = true := a_join (k := 10) (x := 28673) a_1_1_10_28673 a_1_1_10_29697

private theorem a_1_1_10_30721 : aBlock 1 1 10 30721 = true := a_join (k := 9) (x := 30721) a_1_1_9_30721 a_1_1_9_31233

private theorem a_1_1_10_31745 : aBlock 1 1 10 31745 = true := a_join (k := 9) (x := 31745) a_1_1_9_31745 a_1_1_9_32257

private theorem a_1_1_11_30721 : aBlock 1 1 11 30721 = true := a_join (k := 10) (x := 30721) a_1_1_10_30721 a_1_1_10_31745

private theorem a_1_1_12_28673 : aBlock 1 1 12 28673 = true := a_join (k := 11) (x := 28673) a_1_1_11_28673 a_1_1_11_30721

private theorem a_1_1_13_24577 : aBlock 1 1 13 24577 = true := a_join (k := 12) (x := 24577) a_1_1_12_24577 a_1_1_12_28673

private theorem a_1_1_14_16385 : aBlock 1 1 14 16385 = true := a_join (k := 13) (x := 16385) a_1_1_13_16385 a_1_1_13_24577

private theorem a_1_1_15_1 : aBlock 1 1 15 1 = true := a_join (k := 14) (x := 1) a_1_1_14_1 a_1_1_14_16385

private theorem a_1_1_10_32769 : aBlock 1 1 10 32769 = true := a_join (k := 9) (x := 32769) a_1_1_9_32769 a_1_1_9_33281

private theorem a_1_1_10_33793 : aBlock 1 1 10 33793 = true := a_join (k := 9) (x := 33793) a_1_1_9_33793 a_1_1_9_34305

private theorem a_1_1_11_32769 : aBlock 1 1 11 32769 = true := a_join (k := 10) (x := 32769) a_1_1_10_32769 a_1_1_10_33793

private theorem a_1_1_10_34817 : aBlock 1 1 10 34817 = true := a_join (k := 9) (x := 34817) a_1_1_9_34817 a_1_1_9_35329

private theorem a_1_1_10_35841 : aBlock 1 1 10 35841 = true := a_join (k := 9) (x := 35841) a_1_1_9_35841 a_1_1_9_36353

private theorem a_1_1_11_34817 : aBlock 1 1 11 34817 = true := a_join (k := 10) (x := 34817) a_1_1_10_34817 a_1_1_10_35841

private theorem a_1_1_12_32769 : aBlock 1 1 12 32769 = true := a_join (k := 11) (x := 32769) a_1_1_11_32769 a_1_1_11_34817

private theorem a_1_1_10_36865 : aBlock 1 1 10 36865 = true := a_join (k := 9) (x := 36865) a_1_1_9_36865 a_1_1_9_37377

private theorem a_1_1_10_37889 : aBlock 1 1 10 37889 = true := a_join (k := 9) (x := 37889) a_1_1_9_37889 a_1_1_9_38401

private theorem a_1_1_11_36865 : aBlock 1 1 11 36865 = true := a_join (k := 10) (x := 36865) a_1_1_10_36865 a_1_1_10_37889

private theorem a_1_1_10_38913 : aBlock 1 1 10 38913 = true := a_join (k := 9) (x := 38913) a_1_1_9_38913 a_1_1_9_39425

private theorem a_1_1_10_39937 : aBlock 1 1 10 39937 = true := a_join (k := 9) (x := 39937) a_1_1_9_39937 a_1_1_9_40449

private theorem a_1_1_11_38913 : aBlock 1 1 11 38913 = true := a_join (k := 10) (x := 38913) a_1_1_10_38913 a_1_1_10_39937

private theorem a_1_1_12_36865 : aBlock 1 1 12 36865 = true := a_join (k := 11) (x := 36865) a_1_1_11_36865 a_1_1_11_38913

private theorem a_1_1_13_32769 : aBlock 1 1 13 32769 = true := a_join (k := 12) (x := 32769) a_1_1_12_32769 a_1_1_12_36865

private theorem a_1_1_10_40961 : aBlock 1 1 10 40961 = true := a_join (k := 9) (x := 40961) a_1_1_9_40961 a_1_1_9_41473

private theorem a_1_1_10_41985 : aBlock 1 1 10 41985 = true := a_join (k := 9) (x := 41985) a_1_1_9_41985 a_1_1_9_42497

private theorem a_1_1_11_40961 : aBlock 1 1 11 40961 = true := a_join (k := 10) (x := 40961) a_1_1_10_40961 a_1_1_10_41985

private theorem a_1_1_10_43009 : aBlock 1 1 10 43009 = true := a_join (k := 9) (x := 43009) a_1_1_9_43009 a_1_1_9_43521

private theorem a_1_1_10_44033 : aBlock 1 1 10 44033 = true := a_join (k := 9) (x := 44033) a_1_1_9_44033 a_1_1_9_44545

private theorem a_1_1_11_43009 : aBlock 1 1 11 43009 = true := a_join (k := 10) (x := 43009) a_1_1_10_43009 a_1_1_10_44033

private theorem a_1_1_12_40961 : aBlock 1 1 12 40961 = true := a_join (k := 11) (x := 40961) a_1_1_11_40961 a_1_1_11_43009

private theorem a_1_1_10_45057 : aBlock 1 1 10 45057 = true := a_join (k := 9) (x := 45057) a_1_1_9_45057 a_1_1_9_45569

private theorem a_1_1_11_45057 : aBlock 1 1 11 45057 = true := a_join (k := 10) (x := 45057) a_1_1_10_45057 a_1_1_10_46081

private theorem a_1_1_12_45057 : aBlock 1 1 12 45057 = true := a_join (k := 11) (x := 45057) a_1_1_11_45057 a_1_1_11_47105

private theorem a_1_1_13_40961 : aBlock 1 1 13 40961 = true := a_join (k := 12) (x := 40961) a_1_1_12_40961 a_1_1_12_45057

private theorem a_1_1_14_32769 : aBlock 1 1 14 32769 = true := a_join (k := 13) (x := 32769) a_1_1_13_32769 a_1_1_13_40961

private theorem a_1_1_15_32769 : aBlock 1 1 15 32769 = true := a_join (k := 14) (x := 32769) a_1_1_14_32769 a_1_1_14_49153

private theorem a_1_1_16_1 : aBlock 1 1 16 1 = true := a_join (k := 15) (x := 1) a_1_1_15_1 a_1_1_15_32769

private theorem b_1_0_0_1 : bBlock color 1 0 1 = true := b_leaf a_1_1_16_1

private theorem a_1_2_10_1 : aBlock 1 2 10 1 = true := a_join (k := 9) (x := 1) a_1_2_9_1 a_1_2_9_513

private theorem a_1_2_10_1025 : aBlock 1 2 10 1025 = true := a_join (k := 9) (x := 1025) a_1_2_9_1025 a_1_2_9_1537

private theorem a_1_2_11_1 : aBlock 1 2 11 1 = true := a_join (k := 10) (x := 1) a_1_2_10_1 a_1_2_10_1025

private theorem a_1_2_10_2049 : aBlock 1 2 10 2049 = true := a_join (k := 9) (x := 2049) a_1_2_9_2049 a_1_2_9_2561

private theorem a_1_2_10_3073 : aBlock 1 2 10 3073 = true := a_join (k := 9) (x := 3073) a_1_2_9_3073 a_1_2_9_3585

private theorem a_1_2_11_2049 : aBlock 1 2 11 2049 = true := a_join (k := 10) (x := 2049) a_1_2_10_2049 a_1_2_10_3073

private theorem a_1_2_12_1 : aBlock 1 2 12 1 = true := a_join (k := 11) (x := 1) a_1_2_11_1 a_1_2_11_2049

private theorem a_1_2_10_4097 : aBlock 1 2 10 4097 = true := a_join (k := 9) (x := 4097) a_1_2_9_4097 a_1_2_9_4609

private theorem a_1_2_10_5121 : aBlock 1 2 10 5121 = true := a_join (k := 9) (x := 5121) a_1_2_9_5121 a_1_2_9_5633

private theorem a_1_2_11_4097 : aBlock 1 2 11 4097 = true := a_join (k := 10) (x := 4097) a_1_2_10_4097 a_1_2_10_5121

private theorem a_1_2_10_6145 : aBlock 1 2 10 6145 = true := a_join (k := 9) (x := 6145) a_1_2_9_6145 a_1_2_9_6657

private theorem a_1_2_10_7169 : aBlock 1 2 10 7169 = true := a_join (k := 9) (x := 7169) a_1_2_9_7169 a_1_2_9_7681

private theorem a_1_2_11_6145 : aBlock 1 2 11 6145 = true := a_join (k := 10) (x := 6145) a_1_2_10_6145 a_1_2_10_7169

private theorem a_1_2_12_4097 : aBlock 1 2 12 4097 = true := a_join (k := 11) (x := 4097) a_1_2_11_4097 a_1_2_11_6145

private theorem a_1_2_13_1 : aBlock 1 2 13 1 = true := a_join (k := 12) (x := 1) a_1_2_12_1 a_1_2_12_4097

private theorem a_1_2_10_8193 : aBlock 1 2 10 8193 = true := a_join (k := 9) (x := 8193) a_1_2_9_8193 a_1_2_9_8705

private theorem a_1_2_10_9217 : aBlock 1 2 10 9217 = true := a_join (k := 9) (x := 9217) a_1_2_9_9217 a_1_2_9_9729

private theorem a_1_2_11_8193 : aBlock 1 2 11 8193 = true := a_join (k := 10) (x := 8193) a_1_2_10_8193 a_1_2_10_9217

private theorem a_1_2_10_10241 : aBlock 1 2 10 10241 = true := a_join (k := 9) (x := 10241) a_1_2_9_10241 a_1_2_9_10753

private theorem a_1_2_10_11265 : aBlock 1 2 10 11265 = true := a_join (k := 9) (x := 11265) a_1_2_9_11265 a_1_2_9_11777

private theorem a_1_2_11_10241 : aBlock 1 2 11 10241 = true := a_join (k := 10) (x := 10241) a_1_2_10_10241 a_1_2_10_11265

private theorem a_1_2_12_8193 : aBlock 1 2 12 8193 = true := a_join (k := 11) (x := 8193) a_1_2_11_8193 a_1_2_11_10241

private theorem a_1_2_10_12289 : aBlock 1 2 10 12289 = true := a_join (k := 9) (x := 12289) a_1_2_9_12289 a_1_2_9_12801

private theorem a_1_2_10_13313 : aBlock 1 2 10 13313 = true := a_join (k := 9) (x := 13313) a_1_2_9_13313 a_1_2_9_13825

private theorem a_1_2_11_12289 : aBlock 1 2 11 12289 = true := a_join (k := 10) (x := 12289) a_1_2_10_12289 a_1_2_10_13313

private theorem a_1_2_10_14337 : aBlock 1 2 10 14337 = true := a_join (k := 9) (x := 14337) a_1_2_9_14337 a_1_2_9_14849

private theorem a_1_2_10_15361 : aBlock 1 2 10 15361 = true := a_join (k := 9) (x := 15361) a_1_2_9_15361 a_1_2_9_15873

private theorem a_1_2_11_14337 : aBlock 1 2 11 14337 = true := a_join (k := 10) (x := 14337) a_1_2_10_14337 a_1_2_10_15361

private theorem a_1_2_12_12289 : aBlock 1 2 12 12289 = true := a_join (k := 11) (x := 12289) a_1_2_11_12289 a_1_2_11_14337

private theorem a_1_2_13_8193 : aBlock 1 2 13 8193 = true := a_join (k := 12) (x := 8193) a_1_2_12_8193 a_1_2_12_12289

private theorem a_1_2_14_1 : aBlock 1 2 14 1 = true := a_join (k := 13) (x := 1) a_1_2_13_1 a_1_2_13_8193

private theorem a_1_2_10_16385 : aBlock 1 2 10 16385 = true := a_join (k := 9) (x := 16385) a_1_2_9_16385 a_1_2_9_16897

private theorem a_1_2_10_17409 : aBlock 1 2 10 17409 = true := a_join (k := 9) (x := 17409) a_1_2_9_17409 a_1_2_9_17921

private theorem a_1_2_11_16385 : aBlock 1 2 11 16385 = true := a_join (k := 10) (x := 16385) a_1_2_10_16385 a_1_2_10_17409

private theorem a_1_2_12_16385 : aBlock 1 2 12 16385 = true := a_join (k := 11) (x := 16385) a_1_2_11_16385 a_1_2_11_18433

private theorem a_1_2_13_16385 : aBlock 1 2 13 16385 = true := a_join (k := 12) (x := 16385) a_1_2_12_16385 a_1_2_12_20481

private theorem a_1_2_14_16385 : aBlock 1 2 14 16385 = true := a_join (k := 13) (x := 16385) a_1_2_13_16385 a_1_2_13_24577

private theorem a_1_2_15_1 : aBlock 1 2 15 1 = true := a_join (k := 14) (x := 1) a_1_2_14_1 a_1_2_14_16385

private theorem a_1_2_16_1 : aBlock 1 2 16 1 = true := a_join (k := 15) (x := 1) a_1_2_15_1 a_1_2_15_32769

private theorem b_1_0_0_2 : bBlock color 1 0 2 = true := b_leaf a_1_2_16_1

private theorem b_1_0_1_1 : bBlock color 1 1 1 = true := b_join (k := 0) (x := 1) b_1_0_0_1 b_1_0_0_2

private theorem a_1_3_10_1 : aBlock 1 3 10 1 = true := a_join (k := 9) (x := 1) a_1_3_9_1 a_1_3_9_513

private theorem a_1_3_10_1025 : aBlock 1 3 10 1025 = true := a_join (k := 9) (x := 1025) a_1_3_9_1025 a_1_3_9_1537

private theorem a_1_3_11_1 : aBlock 1 3 11 1 = true := a_join (k := 10) (x := 1) a_1_3_10_1 a_1_3_10_1025

private theorem a_1_3_10_2049 : aBlock 1 3 10 2049 = true := a_join (k := 9) (x := 2049) a_1_3_9_2049 a_1_3_9_2561

private theorem a_1_3_10_3073 : aBlock 1 3 10 3073 = true := a_join (k := 9) (x := 3073) a_1_3_9_3073 a_1_3_9_3585

private theorem a_1_3_11_2049 : aBlock 1 3 11 2049 = true := a_join (k := 10) (x := 2049) a_1_3_10_2049 a_1_3_10_3073

private theorem a_1_3_12_1 : aBlock 1 3 12 1 = true := a_join (k := 11) (x := 1) a_1_3_11_1 a_1_3_11_2049

private theorem a_1_3_10_4097 : aBlock 1 3 10 4097 = true := a_join (k := 9) (x := 4097) a_1_3_9_4097 a_1_3_9_4609

private theorem a_1_3_10_5121 : aBlock 1 3 10 5121 = true := a_join (k := 9) (x := 5121) a_1_3_9_5121 a_1_3_9_5633

private theorem a_1_3_11_4097 : aBlock 1 3 11 4097 = true := a_join (k := 10) (x := 4097) a_1_3_10_4097 a_1_3_10_5121

private theorem a_1_3_10_6145 : aBlock 1 3 10 6145 = true := a_join (k := 9) (x := 6145) a_1_3_9_6145 a_1_3_9_6657

private theorem a_1_3_10_7169 : aBlock 1 3 10 7169 = true := a_join (k := 9) (x := 7169) a_1_3_9_7169 a_1_3_9_7681

private theorem a_1_3_11_6145 : aBlock 1 3 11 6145 = true := a_join (k := 10) (x := 6145) a_1_3_10_6145 a_1_3_10_7169

private theorem a_1_3_12_4097 : aBlock 1 3 12 4097 = true := a_join (k := 11) (x := 4097) a_1_3_11_4097 a_1_3_11_6145

private theorem a_1_3_13_1 : aBlock 1 3 13 1 = true := a_join (k := 12) (x := 1) a_1_3_12_1 a_1_3_12_4097

private theorem a_1_3_10_8193 : aBlock 1 3 10 8193 = true := a_join (k := 9) (x := 8193) a_1_3_9_8193 a_1_3_9_8705

private theorem a_1_3_10_9217 : aBlock 1 3 10 9217 = true := a_join (k := 9) (x := 9217) a_1_3_9_9217 a_1_3_9_9729

private theorem a_1_3_11_8193 : aBlock 1 3 11 8193 = true := a_join (k := 10) (x := 8193) a_1_3_10_8193 a_1_3_10_9217

private theorem a_1_3_12_8193 : aBlock 1 3 12 8193 = true := a_join (k := 11) (x := 8193) a_1_3_11_8193 a_1_3_11_10241

private theorem a_1_3_13_8193 : aBlock 1 3 13 8193 = true := a_join (k := 12) (x := 8193) a_1_3_12_8193 a_1_3_12_12289

private theorem a_1_3_14_1 : aBlock 1 3 14 1 = true := a_join (k := 13) (x := 1) a_1_3_13_1 a_1_3_13_8193

private theorem a_1_3_15_1 : aBlock 1 3 15 1 = true := a_join (k := 14) (x := 1) a_1_3_14_1 a_1_3_14_16385

private theorem a_1_3_16_1 : aBlock 1 3 16 1 = true := a_join (k := 15) (x := 1) a_1_3_15_1 a_1_3_15_32769

private theorem b_1_0_0_3 : bBlock color 1 0 3 = true := b_leaf a_1_3_16_1

private theorem a_1_4_10_1 : aBlock 1 4 10 1 = true := a_join (k := 9) (x := 1) a_1_4_9_1 a_1_4_9_513

private theorem a_1_4_10_1025 : aBlock 1 4 10 1025 = true := a_join (k := 9) (x := 1025) a_1_4_9_1025 a_1_4_9_1537

private theorem a_1_4_11_1 : aBlock 1 4 11 1 = true := a_join (k := 10) (x := 1) a_1_4_10_1 a_1_4_10_1025

private theorem a_1_4_10_2049 : aBlock 1 4 10 2049 = true := a_join (k := 9) (x := 2049) a_1_4_9_2049 a_1_4_9_2561

private theorem a_1_4_10_3073 : aBlock 1 4 10 3073 = true := a_join (k := 9) (x := 3073) a_1_4_9_3073 a_1_4_9_3585

private theorem a_1_4_11_2049 : aBlock 1 4 11 2049 = true := a_join (k := 10) (x := 2049) a_1_4_10_2049 a_1_4_10_3073

private theorem a_1_4_12_1 : aBlock 1 4 12 1 = true := a_join (k := 11) (x := 1) a_1_4_11_1 a_1_4_11_2049

private theorem a_1_4_10_4097 : aBlock 1 4 10 4097 = true := a_join (k := 9) (x := 4097) a_1_4_9_4097 a_1_4_9_4609

private theorem a_1_4_10_5121 : aBlock 1 4 10 5121 = true := a_join (k := 9) (x := 5121) a_1_4_9_5121 a_1_4_9_5633

private theorem a_1_4_11_4097 : aBlock 1 4 11 4097 = true := a_join (k := 10) (x := 4097) a_1_4_10_4097 a_1_4_10_5121

private theorem a_1_4_10_6145 : aBlock 1 4 10 6145 = true := a_join (k := 9) (x := 6145) a_1_4_9_6145 a_1_4_9_6657

private theorem a_1_4_11_6145 : aBlock 1 4 11 6145 = true := a_join (k := 10) (x := 6145) a_1_4_10_6145 a_1_4_10_7169

private theorem a_1_4_12_4097 : aBlock 1 4 12 4097 = true := a_join (k := 11) (x := 4097) a_1_4_11_4097 a_1_4_11_6145

private theorem a_1_4_13_1 : aBlock 1 4 13 1 = true := a_join (k := 12) (x := 1) a_1_4_12_1 a_1_4_12_4097

private theorem a_1_4_14_1 : aBlock 1 4 14 1 = true := a_join (k := 13) (x := 1) a_1_4_13_1 a_1_4_13_8193

private theorem a_1_4_15_1 : aBlock 1 4 15 1 = true := a_join (k := 14) (x := 1) a_1_4_14_1 a_1_4_14_16385

private theorem a_1_4_16_1 : aBlock 1 4 16 1 = true := a_join (k := 15) (x := 1) a_1_4_15_1 a_1_4_15_32769

private theorem b_1_0_0_4 : bBlock color 1 0 4 = true := b_leaf a_1_4_16_1

private theorem b_1_0_1_3 : bBlock color 1 1 3 = true := b_join (k := 0) (x := 3) b_1_0_0_3 b_1_0_0_4

private theorem b_1_0_2_1 : bBlock color 1 2 1 = true := b_join (k := 1) (x := 1) b_1_0_1_1 b_1_0_1_3

private theorem a_1_5_10_1 : aBlock 1 5 10 1 = true := a_join (k := 9) (x := 1) a_1_5_9_1 a_1_5_9_513

private theorem a_1_5_10_1025 : aBlock 1 5 10 1025 = true := a_join (k := 9) (x := 1025) a_1_5_9_1025 a_1_5_9_1537

private theorem a_1_5_11_1 : aBlock 1 5 11 1 = true := a_join (k := 10) (x := 1) a_1_5_10_1 a_1_5_10_1025

private theorem a_1_5_10_2049 : aBlock 1 5 10 2049 = true := a_join (k := 9) (x := 2049) a_1_5_9_2049 a_1_5_9_2561

private theorem a_1_5_10_3073 : aBlock 1 5 10 3073 = true := a_join (k := 9) (x := 3073) a_1_5_9_3073 a_1_5_9_3585

private theorem a_1_5_11_2049 : aBlock 1 5 11 2049 = true := a_join (k := 10) (x := 2049) a_1_5_10_2049 a_1_5_10_3073

private theorem a_1_5_12_1 : aBlock 1 5 12 1 = true := a_join (k := 11) (x := 1) a_1_5_11_1 a_1_5_11_2049

private theorem a_1_5_10_4097 : aBlock 1 5 10 4097 = true := a_join (k := 9) (x := 4097) a_1_5_9_4097 a_1_5_9_4609

private theorem a_1_5_11_4097 : aBlock 1 5 11 4097 = true := a_join (k := 10) (x := 4097) a_1_5_10_4097 a_1_5_10_5121

private theorem a_1_5_12_4097 : aBlock 1 5 12 4097 = true := a_join (k := 11) (x := 4097) a_1_5_11_4097 a_1_5_11_6145

private theorem a_1_5_13_1 : aBlock 1 5 13 1 = true := a_join (k := 12) (x := 1) a_1_5_12_1 a_1_5_12_4097

private theorem a_1_5_14_1 : aBlock 1 5 14 1 = true := a_join (k := 13) (x := 1) a_1_5_13_1 a_1_5_13_8193

private theorem a_1_5_15_1 : aBlock 1 5 15 1 = true := a_join (k := 14) (x := 1) a_1_5_14_1 a_1_5_14_16385

private theorem a_1_5_16_1 : aBlock 1 5 16 1 = true := a_join (k := 15) (x := 1) a_1_5_15_1 a_1_5_15_32769

private theorem b_1_0_0_5 : bBlock color 1 0 5 = true := b_leaf a_1_5_16_1

private theorem a_1_6_10_1 : aBlock 1 6 10 1 = true := a_join (k := 9) (x := 1) a_1_6_9_1 a_1_6_9_513

private theorem a_1_6_10_1025 : aBlock 1 6 10 1025 = true := a_join (k := 9) (x := 1025) a_1_6_9_1025 a_1_6_9_1537

private theorem a_1_6_11_1 : aBlock 1 6 11 1 = true := a_join (k := 10) (x := 1) a_1_6_10_1 a_1_6_10_1025

private theorem a_1_6_10_2049 : aBlock 1 6 10 2049 = true := a_join (k := 9) (x := 2049) a_1_6_9_2049 a_1_6_9_2561

private theorem a_1_6_10_3073 : aBlock 1 6 10 3073 = true := a_join (k := 9) (x := 3073) a_1_6_9_3073 a_1_6_9_3585

private theorem a_1_6_11_2049 : aBlock 1 6 11 2049 = true := a_join (k := 10) (x := 2049) a_1_6_10_2049 a_1_6_10_3073

private theorem a_1_6_12_1 : aBlock 1 6 12 1 = true := a_join (k := 11) (x := 1) a_1_6_11_1 a_1_6_11_2049

private theorem a_1_6_13_1 : aBlock 1 6 13 1 = true := a_join (k := 12) (x := 1) a_1_6_12_1 a_1_6_12_4097

private theorem a_1_6_14_1 : aBlock 1 6 14 1 = true := a_join (k := 13) (x := 1) a_1_6_13_1 a_1_6_13_8193

private theorem a_1_6_15_1 : aBlock 1 6 15 1 = true := a_join (k := 14) (x := 1) a_1_6_14_1 a_1_6_14_16385

private theorem a_1_6_16_1 : aBlock 1 6 16 1 = true := a_join (k := 15) (x := 1) a_1_6_15_1 a_1_6_15_32769

private theorem b_1_0_0_6 : bBlock color 1 0 6 = true := b_leaf a_1_6_16_1

private theorem b_1_0_1_5 : bBlock color 1 1 5 = true := b_join (k := 0) (x := 5) b_1_0_0_5 b_1_0_0_6

private theorem a_1_7_10_1 : aBlock 1 7 10 1 = true := a_join (k := 9) (x := 1) a_1_7_9_1 a_1_7_9_513

private theorem a_1_7_10_1025 : aBlock 1 7 10 1025 = true := a_join (k := 9) (x := 1025) a_1_7_9_1025 a_1_7_9_1537

private theorem a_1_7_11_1 : aBlock 1 7 11 1 = true := a_join (k := 10) (x := 1) a_1_7_10_1 a_1_7_10_1025

private theorem a_1_7_10_2049 : aBlock 1 7 10 2049 = true := a_join (k := 9) (x := 2049) a_1_7_9_2049 a_1_7_9_2561

private theorem a_1_7_11_2049 : aBlock 1 7 11 2049 = true := a_join (k := 10) (x := 2049) a_1_7_10_2049 a_1_7_10_3073

private theorem a_1_7_12_1 : aBlock 1 7 12 1 = true := a_join (k := 11) (x := 1) a_1_7_11_1 a_1_7_11_2049

private theorem a_1_7_13_1 : aBlock 1 7 13 1 = true := a_join (k := 12) (x := 1) a_1_7_12_1 a_1_7_12_4097

private theorem a_1_7_14_1 : aBlock 1 7 14 1 = true := a_join (k := 13) (x := 1) a_1_7_13_1 a_1_7_13_8193

private theorem a_1_7_15_1 : aBlock 1 7 15 1 = true := a_join (k := 14) (x := 1) a_1_7_14_1 a_1_7_14_16385

private theorem a_1_7_16_1 : aBlock 1 7 16 1 = true := a_join (k := 15) (x := 1) a_1_7_15_1 a_1_7_15_32769

private theorem b_1_0_0_7 : bBlock color 1 0 7 = true := b_leaf a_1_7_16_1

private theorem a_1_8_10_1 : aBlock 1 8 10 1 = true := a_join (k := 9) (x := 1) a_1_8_9_1 a_1_8_9_513

private theorem a_1_8_10_1025 : aBlock 1 8 10 1025 = true := a_join (k := 9) (x := 1025) a_1_8_9_1025 a_1_8_9_1537

private theorem a_1_8_11_1 : aBlock 1 8 11 1 = true := a_join (k := 10) (x := 1) a_1_8_10_1 a_1_8_10_1025

private theorem a_1_8_10_2049 : aBlock 1 8 10 2049 = true := a_join (k := 9) (x := 2049) a_1_8_9_2049 a_1_8_9_2561

private theorem a_1_8_11_2049 : aBlock 1 8 11 2049 = true := a_join (k := 10) (x := 2049) a_1_8_10_2049 a_1_8_10_3073

private theorem a_1_8_12_1 : aBlock 1 8 12 1 = true := a_join (k := 11) (x := 1) a_1_8_11_1 a_1_8_11_2049

private theorem a_1_8_13_1 : aBlock 1 8 13 1 = true := a_join (k := 12) (x := 1) a_1_8_12_1 a_1_8_12_4097

private theorem a_1_8_14_1 : aBlock 1 8 14 1 = true := a_join (k := 13) (x := 1) a_1_8_13_1 a_1_8_13_8193

private theorem a_1_8_15_1 : aBlock 1 8 15 1 = true := a_join (k := 14) (x := 1) a_1_8_14_1 a_1_8_14_16385

private theorem a_1_8_16_1 : aBlock 1 8 16 1 = true := a_join (k := 15) (x := 1) a_1_8_15_1 a_1_8_15_32769

private theorem b_1_0_0_8 : bBlock color 1 0 8 = true := b_leaf a_1_8_16_1

private theorem b_1_0_1_7 : bBlock color 1 1 7 = true := b_join (k := 0) (x := 7) b_1_0_0_7 b_1_0_0_8

private theorem b_1_0_2_5 : bBlock color 1 2 5 = true := b_join (k := 1) (x := 5) b_1_0_1_5 b_1_0_1_7

private theorem b_1_0_3_1 : bBlock color 1 3 1 = true := b_join (k := 2) (x := 1) b_1_0_2_1 b_1_0_2_5

private theorem a_1_9_10_1 : aBlock 1 9 10 1 = true := a_join (k := 9) (x := 1) a_1_9_9_1 a_1_9_9_513

private theorem a_1_9_10_1025 : aBlock 1 9 10 1025 = true := a_join (k := 9) (x := 1025) a_1_9_9_1025 a_1_9_9_1537

private theorem a_1_9_11_1 : aBlock 1 9 11 1 = true := a_join (k := 10) (x := 1) a_1_9_10_1 a_1_9_10_1025

private theorem a_1_9_12_1 : aBlock 1 9 12 1 = true := a_join (k := 11) (x := 1) a_1_9_11_1 a_1_9_11_2049

private theorem a_1_9_13_1 : aBlock 1 9 13 1 = true := a_join (k := 12) (x := 1) a_1_9_12_1 a_1_9_12_4097

private theorem a_1_9_14_1 : aBlock 1 9 14 1 = true := a_join (k := 13) (x := 1) a_1_9_13_1 a_1_9_13_8193

private theorem a_1_9_15_1 : aBlock 1 9 15 1 = true := a_join (k := 14) (x := 1) a_1_9_14_1 a_1_9_14_16385

private theorem a_1_9_16_1 : aBlock 1 9 16 1 = true := a_join (k := 15) (x := 1) a_1_9_15_1 a_1_9_15_32769

private theorem b_1_0_0_9 : bBlock color 1 0 9 = true := b_leaf a_1_9_16_1

private theorem a_1_10_10_1 : aBlock 1 10 10 1 = true := a_join (k := 9) (x := 1) a_1_10_9_1 a_1_10_9_513

private theorem a_1_10_10_1025 : aBlock 1 10 10 1025 = true := a_join (k := 9) (x := 1025) a_1_10_9_1025 a_1_10_9_1537

private theorem a_1_10_11_1 : aBlock 1 10 11 1 = true := a_join (k := 10) (x := 1) a_1_10_10_1 a_1_10_10_1025

private theorem a_1_10_12_1 : aBlock 1 10 12 1 = true := a_join (k := 11) (x := 1) a_1_10_11_1 a_1_10_11_2049

private theorem a_1_10_13_1 : aBlock 1 10 13 1 = true := a_join (k := 12) (x := 1) a_1_10_12_1 a_1_10_12_4097

private theorem a_1_10_14_1 : aBlock 1 10 14 1 = true := a_join (k := 13) (x := 1) a_1_10_13_1 a_1_10_13_8193

private theorem a_1_10_15_1 : aBlock 1 10 15 1 = true := a_join (k := 14) (x := 1) a_1_10_14_1 a_1_10_14_16385

private theorem a_1_10_16_1 : aBlock 1 10 16 1 = true := a_join (k := 15) (x := 1) a_1_10_15_1 a_1_10_15_32769

private theorem b_1_0_0_10 : bBlock color 1 0 10 = true := b_leaf a_1_10_16_1

private theorem b_1_0_1_9 : bBlock color 1 1 9 = true := b_join (k := 0) (x := 9) b_1_0_0_9 b_1_0_0_10

private theorem a_1_11_10_1 : aBlock 1 11 10 1 = true := a_join (k := 9) (x := 1) a_1_11_9_1 a_1_11_9_513

private theorem a_1_11_10_1025 : aBlock 1 11 10 1025 = true := a_join (k := 9) (x := 1025) a_1_11_9_1025 a_1_11_9_1537

private theorem a_1_11_11_1 : aBlock 1 11 11 1 = true := a_join (k := 10) (x := 1) a_1_11_10_1 a_1_11_10_1025

private theorem a_1_11_12_1 : aBlock 1 11 12 1 = true := a_join (k := 11) (x := 1) a_1_11_11_1 a_1_11_11_2049

private theorem a_1_11_13_1 : aBlock 1 11 13 1 = true := a_join (k := 12) (x := 1) a_1_11_12_1 a_1_11_12_4097

private theorem a_1_11_14_1 : aBlock 1 11 14 1 = true := a_join (k := 13) (x := 1) a_1_11_13_1 a_1_11_13_8193

private theorem a_1_11_15_1 : aBlock 1 11 15 1 = true := a_join (k := 14) (x := 1) a_1_11_14_1 a_1_11_14_16385

private theorem a_1_11_16_1 : aBlock 1 11 16 1 = true := a_join (k := 15) (x := 1) a_1_11_15_1 a_1_11_15_32769

private theorem b_1_0_0_11 : bBlock color 1 0 11 = true := b_leaf a_1_11_16_1

private theorem a_1_12_10_1 : aBlock 1 12 10 1 = true := a_join (k := 9) (x := 1) a_1_12_9_1 a_1_12_9_513

private theorem a_1_12_10_1025 : aBlock 1 12 10 1025 = true := a_join (k := 9) (x := 1025) a_1_12_9_1025 a_1_12_9_1537

private theorem a_1_12_11_1 : aBlock 1 12 11 1 = true := a_join (k := 10) (x := 1) a_1_12_10_1 a_1_12_10_1025

private theorem a_1_12_12_1 : aBlock 1 12 12 1 = true := a_join (k := 11) (x := 1) a_1_12_11_1 a_1_12_11_2049

private theorem a_1_12_13_1 : aBlock 1 12 13 1 = true := a_join (k := 12) (x := 1) a_1_12_12_1 a_1_12_12_4097

private theorem a_1_12_14_1 : aBlock 1 12 14 1 = true := a_join (k := 13) (x := 1) a_1_12_13_1 a_1_12_13_8193

private theorem a_1_12_15_1 : aBlock 1 12 15 1 = true := a_join (k := 14) (x := 1) a_1_12_14_1 a_1_12_14_16385

private theorem a_1_12_16_1 : aBlock 1 12 16 1 = true := a_join (k := 15) (x := 1) a_1_12_15_1 a_1_12_15_32769

private theorem b_1_0_0_12 : bBlock color 1 0 12 = true := b_leaf a_1_12_16_1

private theorem b_1_0_1_11 : bBlock color 1 1 11 = true := b_join (k := 0) (x := 11) b_1_0_0_11 b_1_0_0_12

private theorem b_1_0_2_9 : bBlock color 1 2 9 = true := b_join (k := 1) (x := 9) b_1_0_1_9 b_1_0_1_11

private theorem a_1_13_10_1 : aBlock 1 13 10 1 = true := a_join (k := 9) (x := 1) a_1_13_9_1 a_1_13_9_513

private theorem a_1_13_11_1 : aBlock 1 13 11 1 = true := a_join (k := 10) (x := 1) a_1_13_10_1 a_1_13_10_1025

private theorem a_1_13_12_1 : aBlock 1 13 12 1 = true := a_join (k := 11) (x := 1) a_1_13_11_1 a_1_13_11_2049

private theorem a_1_13_13_1 : aBlock 1 13 13 1 = true := a_join (k := 12) (x := 1) a_1_13_12_1 a_1_13_12_4097

private theorem a_1_13_14_1 : aBlock 1 13 14 1 = true := a_join (k := 13) (x := 1) a_1_13_13_1 a_1_13_13_8193

private theorem a_1_13_15_1 : aBlock 1 13 15 1 = true := a_join (k := 14) (x := 1) a_1_13_14_1 a_1_13_14_16385

private theorem a_1_13_16_1 : aBlock 1 13 16 1 = true := a_join (k := 15) (x := 1) a_1_13_15_1 a_1_13_15_32769

private theorem b_1_0_0_13 : bBlock color 1 0 13 = true := b_leaf a_1_13_16_1

private theorem a_1_14_10_1 : aBlock 1 14 10 1 = true := a_join (k := 9) (x := 1) a_1_14_9_1 a_1_14_9_513

private theorem a_1_14_11_1 : aBlock 1 14 11 1 = true := a_join (k := 10) (x := 1) a_1_14_10_1 a_1_14_10_1025

private theorem a_1_14_12_1 : aBlock 1 14 12 1 = true := a_join (k := 11) (x := 1) a_1_14_11_1 a_1_14_11_2049

private theorem a_1_14_13_1 : aBlock 1 14 13 1 = true := a_join (k := 12) (x := 1) a_1_14_12_1 a_1_14_12_4097

private theorem a_1_14_14_1 : aBlock 1 14 14 1 = true := a_join (k := 13) (x := 1) a_1_14_13_1 a_1_14_13_8193

private theorem a_1_14_15_1 : aBlock 1 14 15 1 = true := a_join (k := 14) (x := 1) a_1_14_14_1 a_1_14_14_16385

private theorem a_1_14_16_1 : aBlock 1 14 16 1 = true := a_join (k := 15) (x := 1) a_1_14_15_1 a_1_14_15_32769

private theorem b_1_0_0_14 : bBlock color 1 0 14 = true := b_leaf a_1_14_16_1

private theorem b_1_0_1_13 : bBlock color 1 1 13 = true := b_join (k := 0) (x := 13) b_1_0_0_13 b_1_0_0_14

private theorem a_1_15_10_1 : aBlock 1 15 10 1 = true := a_join (k := 9) (x := 1) a_1_15_9_1 a_1_15_9_513

private theorem a_1_15_11_1 : aBlock 1 15 11 1 = true := a_join (k := 10) (x := 1) a_1_15_10_1 a_1_15_10_1025

private theorem a_1_15_12_1 : aBlock 1 15 12 1 = true := a_join (k := 11) (x := 1) a_1_15_11_1 a_1_15_11_2049

private theorem a_1_15_13_1 : aBlock 1 15 13 1 = true := a_join (k := 12) (x := 1) a_1_15_12_1 a_1_15_12_4097

private theorem a_1_15_14_1 : aBlock 1 15 14 1 = true := a_join (k := 13) (x := 1) a_1_15_13_1 a_1_15_13_8193

private theorem a_1_15_15_1 : aBlock 1 15 15 1 = true := a_join (k := 14) (x := 1) a_1_15_14_1 a_1_15_14_16385

private theorem a_1_15_16_1 : aBlock 1 15 16 1 = true := a_join (k := 15) (x := 1) a_1_15_15_1 a_1_15_15_32769

private theorem b_1_0_0_15 : bBlock color 1 0 15 = true := b_leaf a_1_15_16_1

private theorem a_1_16_10_1 : aBlock 1 16 10 1 = true := a_join (k := 9) (x := 1) a_1_16_9_1 a_1_16_9_513

private theorem a_1_16_11_1 : aBlock 1 16 11 1 = true := a_join (k := 10) (x := 1) a_1_16_10_1 a_1_16_10_1025

private theorem a_1_16_12_1 : aBlock 1 16 12 1 = true := a_join (k := 11) (x := 1) a_1_16_11_1 a_1_16_11_2049

private theorem a_1_16_13_1 : aBlock 1 16 13 1 = true := a_join (k := 12) (x := 1) a_1_16_12_1 a_1_16_12_4097

private theorem a_1_16_14_1 : aBlock 1 16 14 1 = true := a_join (k := 13) (x := 1) a_1_16_13_1 a_1_16_13_8193

private theorem a_1_16_15_1 : aBlock 1 16 15 1 = true := a_join (k := 14) (x := 1) a_1_16_14_1 a_1_16_14_16385

private theorem a_1_16_16_1 : aBlock 1 16 16 1 = true := a_join (k := 15) (x := 1) a_1_16_15_1 a_1_16_15_32769

private theorem b_1_0_0_16 : bBlock color 1 0 16 = true := b_leaf a_1_16_16_1

private theorem b_1_0_1_15 : bBlock color 1 1 15 = true := b_join (k := 0) (x := 15) b_1_0_0_15 b_1_0_0_16

private theorem b_1_0_2_13 : bBlock color 1 2 13 = true := b_join (k := 1) (x := 13) b_1_0_1_13 b_1_0_1_15

private theorem b_1_0_3_9 : bBlock color 1 3 9 = true := b_join (k := 2) (x := 9) b_1_0_2_9 b_1_0_2_13

private theorem b_1_0_4_1 : bBlock color 1 4 1 = true := b_join (k := 3) (x := 1) b_1_0_3_1 b_1_0_3_9

private theorem a_1_17_10_1 : aBlock 1 17 10 1 = true := a_join (k := 9) (x := 1) a_1_17_9_1 a_1_17_9_513

private theorem a_1_17_11_1 : aBlock 1 17 11 1 = true := a_join (k := 10) (x := 1) a_1_17_10_1 a_1_17_10_1025

private theorem a_1_17_12_1 : aBlock 1 17 12 1 = true := a_join (k := 11) (x := 1) a_1_17_11_1 a_1_17_11_2049

private theorem a_1_17_13_1 : aBlock 1 17 13 1 = true := a_join (k := 12) (x := 1) a_1_17_12_1 a_1_17_12_4097

private theorem a_1_17_14_1 : aBlock 1 17 14 1 = true := a_join (k := 13) (x := 1) a_1_17_13_1 a_1_17_13_8193

private theorem a_1_17_15_1 : aBlock 1 17 15 1 = true := a_join (k := 14) (x := 1) a_1_17_14_1 a_1_17_14_16385

private theorem a_1_17_16_1 : aBlock 1 17 16 1 = true := a_join (k := 15) (x := 1) a_1_17_15_1 a_1_17_15_32769

private theorem b_1_0_0_17 : bBlock color 1 0 17 = true := b_leaf a_1_17_16_1

private theorem a_1_18_10_1 : aBlock 1 18 10 1 = true := a_join (k := 9) (x := 1) a_1_18_9_1 a_1_18_9_513

private theorem a_1_18_11_1 : aBlock 1 18 11 1 = true := a_join (k := 10) (x := 1) a_1_18_10_1 a_1_18_10_1025

private theorem a_1_18_12_1 : aBlock 1 18 12 1 = true := a_join (k := 11) (x := 1) a_1_18_11_1 a_1_18_11_2049

private theorem a_1_18_13_1 : aBlock 1 18 13 1 = true := a_join (k := 12) (x := 1) a_1_18_12_1 a_1_18_12_4097

private theorem a_1_18_14_1 : aBlock 1 18 14 1 = true := a_join (k := 13) (x := 1) a_1_18_13_1 a_1_18_13_8193

private theorem a_1_18_15_1 : aBlock 1 18 15 1 = true := a_join (k := 14) (x := 1) a_1_18_14_1 a_1_18_14_16385

private theorem a_1_18_16_1 : aBlock 1 18 16 1 = true := a_join (k := 15) (x := 1) a_1_18_15_1 a_1_18_15_32769

private theorem b_1_0_0_18 : bBlock color 1 0 18 = true := b_leaf a_1_18_16_1

private theorem b_1_0_1_17 : bBlock color 1 1 17 = true := b_join (k := 0) (x := 17) b_1_0_0_17 b_1_0_0_18

private theorem a_1_19_10_1 : aBlock 1 19 10 1 = true := a_join (k := 9) (x := 1) a_1_19_9_1 a_1_19_9_513

private theorem a_1_19_11_1 : aBlock 1 19 11 1 = true := a_join (k := 10) (x := 1) a_1_19_10_1 a_1_19_10_1025

private theorem a_1_19_12_1 : aBlock 1 19 12 1 = true := a_join (k := 11) (x := 1) a_1_19_11_1 a_1_19_11_2049

private theorem a_1_19_13_1 : aBlock 1 19 13 1 = true := a_join (k := 12) (x := 1) a_1_19_12_1 a_1_19_12_4097

private theorem a_1_19_14_1 : aBlock 1 19 14 1 = true := a_join (k := 13) (x := 1) a_1_19_13_1 a_1_19_13_8193

private theorem a_1_19_15_1 : aBlock 1 19 15 1 = true := a_join (k := 14) (x := 1) a_1_19_14_1 a_1_19_14_16385

private theorem a_1_19_16_1 : aBlock 1 19 16 1 = true := a_join (k := 15) (x := 1) a_1_19_15_1 a_1_19_15_32769

private theorem b_1_0_0_19 : bBlock color 1 0 19 = true := b_leaf a_1_19_16_1

private theorem a_1_20_10_1 : aBlock 1 20 10 1 = true := a_join (k := 9) (x := 1) a_1_20_9_1 a_1_20_9_513

private theorem a_1_20_11_1 : aBlock 1 20 11 1 = true := a_join (k := 10) (x := 1) a_1_20_10_1 a_1_20_10_1025

private theorem a_1_20_12_1 : aBlock 1 20 12 1 = true := a_join (k := 11) (x := 1) a_1_20_11_1 a_1_20_11_2049

private theorem a_1_20_13_1 : aBlock 1 20 13 1 = true := a_join (k := 12) (x := 1) a_1_20_12_1 a_1_20_12_4097

private theorem a_1_20_14_1 : aBlock 1 20 14 1 = true := a_join (k := 13) (x := 1) a_1_20_13_1 a_1_20_13_8193

private theorem a_1_20_15_1 : aBlock 1 20 15 1 = true := a_join (k := 14) (x := 1) a_1_20_14_1 a_1_20_14_16385

private theorem a_1_20_16_1 : aBlock 1 20 16 1 = true := a_join (k := 15) (x := 1) a_1_20_15_1 a_1_20_15_32769

private theorem b_1_0_0_20 : bBlock color 1 0 20 = true := b_leaf a_1_20_16_1

private theorem b_1_0_1_19 : bBlock color 1 1 19 = true := b_join (k := 0) (x := 19) b_1_0_0_19 b_1_0_0_20

private theorem b_1_0_2_17 : bBlock color 1 2 17 = true := b_join (k := 1) (x := 17) b_1_0_1_17 b_1_0_1_19

private theorem a_1_21_10_1 : aBlock 1 21 10 1 = true := a_join (k := 9) (x := 1) a_1_21_9_1 a_1_21_9_513

private theorem a_1_21_11_1 : aBlock 1 21 11 1 = true := a_join (k := 10) (x := 1) a_1_21_10_1 a_1_21_10_1025

private theorem a_1_21_12_1 : aBlock 1 21 12 1 = true := a_join (k := 11) (x := 1) a_1_21_11_1 a_1_21_11_2049

private theorem a_1_21_13_1 : aBlock 1 21 13 1 = true := a_join (k := 12) (x := 1) a_1_21_12_1 a_1_21_12_4097

private theorem a_1_21_14_1 : aBlock 1 21 14 1 = true := a_join (k := 13) (x := 1) a_1_21_13_1 a_1_21_13_8193

private theorem a_1_21_15_1 : aBlock 1 21 15 1 = true := a_join (k := 14) (x := 1) a_1_21_14_1 a_1_21_14_16385

private theorem a_1_21_16_1 : aBlock 1 21 16 1 = true := a_join (k := 15) (x := 1) a_1_21_15_1 a_1_21_15_32769

private theorem b_1_0_0_21 : bBlock color 1 0 21 = true := b_leaf a_1_21_16_1

private theorem a_1_22_10_1 : aBlock 1 22 10 1 = true := a_join (k := 9) (x := 1) a_1_22_9_1 a_1_22_9_513

private theorem a_1_22_11_1 : aBlock 1 22 11 1 = true := a_join (k := 10) (x := 1) a_1_22_10_1 a_1_22_10_1025

private theorem a_1_22_12_1 : aBlock 1 22 12 1 = true := a_join (k := 11) (x := 1) a_1_22_11_1 a_1_22_11_2049

private theorem a_1_22_13_1 : aBlock 1 22 13 1 = true := a_join (k := 12) (x := 1) a_1_22_12_1 a_1_22_12_4097

private theorem a_1_22_14_1 : aBlock 1 22 14 1 = true := a_join (k := 13) (x := 1) a_1_22_13_1 a_1_22_13_8193

private theorem a_1_22_15_1 : aBlock 1 22 15 1 = true := a_join (k := 14) (x := 1) a_1_22_14_1 a_1_22_14_16385

private theorem a_1_22_16_1 : aBlock 1 22 16 1 = true := a_join (k := 15) (x := 1) a_1_22_15_1 a_1_22_15_32769

private theorem b_1_0_0_22 : bBlock color 1 0 22 = true := b_leaf a_1_22_16_1

private theorem b_1_0_1_21 : bBlock color 1 1 21 = true := b_join (k := 0) (x := 21) b_1_0_0_21 b_1_0_0_22

private theorem a_1_23_10_1 : aBlock 1 23 10 1 = true := a_join (k := 9) (x := 1) a_1_23_9_1 a_1_23_9_513

private theorem a_1_23_11_1 : aBlock 1 23 11 1 = true := a_join (k := 10) (x := 1) a_1_23_10_1 a_1_23_10_1025

private theorem a_1_23_12_1 : aBlock 1 23 12 1 = true := a_join (k := 11) (x := 1) a_1_23_11_1 a_1_23_11_2049

private theorem a_1_23_13_1 : aBlock 1 23 13 1 = true := a_join (k := 12) (x := 1) a_1_23_12_1 a_1_23_12_4097

private theorem a_1_23_14_1 : aBlock 1 23 14 1 = true := a_join (k := 13) (x := 1) a_1_23_13_1 a_1_23_13_8193

private theorem a_1_23_15_1 : aBlock 1 23 15 1 = true := a_join (k := 14) (x := 1) a_1_23_14_1 a_1_23_14_16385

private theorem a_1_23_16_1 : aBlock 1 23 16 1 = true := a_join (k := 15) (x := 1) a_1_23_15_1 a_1_23_15_32769

private theorem b_1_0_0_23 : bBlock color 1 0 23 = true := b_leaf a_1_23_16_1

private theorem a_1_24_10_1 : aBlock 1 24 10 1 = true := a_join (k := 9) (x := 1) a_1_24_9_1 a_1_24_9_513

private theorem a_1_24_11_1 : aBlock 1 24 11 1 = true := a_join (k := 10) (x := 1) a_1_24_10_1 a_1_24_10_1025

private theorem a_1_24_12_1 : aBlock 1 24 12 1 = true := a_join (k := 11) (x := 1) a_1_24_11_1 a_1_24_11_2049

private theorem a_1_24_13_1 : aBlock 1 24 13 1 = true := a_join (k := 12) (x := 1) a_1_24_12_1 a_1_24_12_4097

private theorem a_1_24_14_1 : aBlock 1 24 14 1 = true := a_join (k := 13) (x := 1) a_1_24_13_1 a_1_24_13_8193

private theorem a_1_24_15_1 : aBlock 1 24 15 1 = true := a_join (k := 14) (x := 1) a_1_24_14_1 a_1_24_14_16385

private theorem a_1_24_16_1 : aBlock 1 24 16 1 = true := a_join (k := 15) (x := 1) a_1_24_15_1 a_1_24_15_32769

private theorem b_1_0_0_24 : bBlock color 1 0 24 = true := b_leaf a_1_24_16_1

private theorem b_1_0_1_23 : bBlock color 1 1 23 = true := b_join (k := 0) (x := 23) b_1_0_0_23 b_1_0_0_24

private theorem b_1_0_2_21 : bBlock color 1 2 21 = true := b_join (k := 1) (x := 21) b_1_0_1_21 b_1_0_1_23

private theorem b_1_0_3_17 : bBlock color 1 3 17 = true := b_join (k := 2) (x := 17) b_1_0_2_17 b_1_0_2_21

private theorem b_1_0_1_25 : bBlock color 1 1 25 = true := b_join (k := 0) (x := 25) b_1_0_0_25 b_1_0_0_26

private theorem b_1_0_1_27 : bBlock color 1 1 27 = true := b_join (k := 0) (x := 27) b_1_0_0_27 b_1_0_0_28

private theorem b_1_0_2_25 : bBlock color 1 2 25 = true := b_join (k := 1) (x := 25) b_1_0_1_25 b_1_0_1_27

private theorem b_1_0_1_29 : bBlock color 1 1 29 = true := b_join (k := 0) (x := 29) b_1_0_0_29 b_1_0_0_30

private theorem b_1_0_1_31 : bBlock color 1 1 31 = true := b_join (k := 0) (x := 31) b_1_0_0_31 b_1_0_0_32

private theorem b_1_0_2_29 : bBlock color 1 2 29 = true := b_join (k := 1) (x := 29) b_1_0_1_29 b_1_0_1_31

private theorem b_1_0_3_25 : bBlock color 1 3 25 = true := b_join (k := 2) (x := 25) b_1_0_2_25 b_1_0_2_29

private theorem b_1_0_4_17 : bBlock color 1 4 17 = true := b_join (k := 3) (x := 17) b_1_0_3_17 b_1_0_3_25

private theorem b_1_0_5_1 : bBlock color 1 5 1 = true := b_join (k := 4) (x := 1) b_1_0_4_1 b_1_0_4_17

private theorem b_1_0_1_33 : bBlock color 1 1 33 = true := b_join (k := 0) (x := 33) b_1_0_0_33 b_1_0_0_34

private theorem b_1_0_1_35 : bBlock color 1 1 35 = true := b_join (k := 0) (x := 35) b_1_0_0_35 b_1_0_0_36

private theorem b_1_0_2_33 : bBlock color 1 2 33 = true := b_join (k := 1) (x := 33) b_1_0_1_33 b_1_0_1_35

private theorem b_1_0_1_37 : bBlock color 1 1 37 = true := b_join (k := 0) (x := 37) b_1_0_0_37 b_1_0_0_38

private theorem b_1_0_1_39 : bBlock color 1 1 39 = true := b_join (k := 0) (x := 39) b_1_0_0_39 b_1_0_0_40

private theorem b_1_0_2_37 : bBlock color 1 2 37 = true := b_join (k := 1) (x := 37) b_1_0_1_37 b_1_0_1_39

private theorem b_1_0_3_33 : bBlock color 1 3 33 = true := b_join (k := 2) (x := 33) b_1_0_2_33 b_1_0_2_37

private theorem b_1_0_1_41 : bBlock color 1 1 41 = true := b_join (k := 0) (x := 41) b_1_0_0_41 b_1_0_0_42

private theorem b_1_0_2_41 : bBlock color 1 2 41 = true := b_join (k := 1) (x := 41) b_1_0_1_41 b_1_0_1_43

private theorem b_1_0_2_45 : bBlock color 1 2 45 = true := b_join (k := 1) (x := 45) b_1_0_1_45 b_1_0_1_47

private theorem b_1_0_3_41 : bBlock color 1 3 41 = true := b_join (k := 2) (x := 41) b_1_0_2_41 b_1_0_2_45

private theorem b_1_0_4_33 : bBlock color 1 4 33 = true := b_join (k := 3) (x := 33) b_1_0_3_33 b_1_0_3_41

private theorem b_1_0_2_49 : bBlock color 1 2 49 = true := b_join (k := 1) (x := 49) b_1_0_1_49 b_1_0_1_51

private theorem b_1_0_2_53 : bBlock color 1 2 53 = true := b_join (k := 1) (x := 53) b_1_0_1_53 b_1_0_1_55

private theorem b_1_0_3_49 : bBlock color 1 3 49 = true := b_join (k := 2) (x := 49) b_1_0_2_49 b_1_0_2_53

private theorem b_1_0_2_57 : bBlock color 1 2 57 = true := b_join (k := 1) (x := 57) b_1_0_1_57 b_1_0_1_59

private theorem b_1_0_2_61 : bBlock color 1 2 61 = true := b_join (k := 1) (x := 61) b_1_0_1_61 b_1_0_1_63

private theorem b_1_0_3_57 : bBlock color 1 3 57 = true := b_join (k := 2) (x := 57) b_1_0_2_57 b_1_0_2_61

private theorem b_1_0_4_49 : bBlock color 1 4 49 = true := b_join (k := 3) (x := 49) b_1_0_3_49 b_1_0_3_57

private theorem b_1_0_5_33 : bBlock color 1 5 33 = true := b_join (k := 4) (x := 33) b_1_0_4_33 b_1_0_4_49

private theorem b_1_0_6_1 : bBlock color 1 6 1 = true := b_join (k := 5) (x := 1) b_1_0_5_1 b_1_0_5_33

private theorem b_1_0_2_65 : bBlock color 1 2 65 = true := b_join (k := 1) (x := 65) b_1_0_1_65 b_1_0_1_67

private theorem b_1_0_3_65 : bBlock color 1 3 65 = true := b_join (k := 2) (x := 65) b_1_0_2_65 b_1_0_2_69

private theorem b_1_0_3_73 : bBlock color 1 3 73 = true := b_join (k := 2) (x := 73) b_1_0_2_73 b_1_0_2_77

private theorem b_1_0_4_65 : bBlock color 1 4 65 = true := b_join (k := 3) (x := 65) b_1_0_3_65 b_1_0_3_73

private theorem b_1_0_3_81 : bBlock color 1 3 81 = true := b_join (k := 2) (x := 81) b_1_0_2_81 b_1_0_2_85

private theorem b_1_0_3_89 : bBlock color 1 3 89 = true := b_join (k := 2) (x := 89) b_1_0_2_89 b_1_0_2_93

private theorem b_1_0_4_81 : bBlock color 1 4 81 = true := b_join (k := 3) (x := 81) b_1_0_3_81 b_1_0_3_89

private theorem b_1_0_5_65 : bBlock color 1 5 65 = true := b_join (k := 4) (x := 65) b_1_0_4_65 b_1_0_4_81

private theorem b_1_0_3_97 : bBlock color 1 3 97 = true := b_join (k := 2) (x := 97) b_1_0_2_97 b_1_0_2_101

private theorem b_1_0_3_105 : bBlock color 1 3 105 = true := b_join (k := 2) (x := 105) b_1_0_2_105 b_1_0_2_109

private theorem b_1_0_4_97 : bBlock color 1 4 97 = true := b_join (k := 3) (x := 97) b_1_0_3_97 b_1_0_3_105

private theorem b_1_0_3_113 : bBlock color 1 3 113 = true := b_join (k := 2) (x := 113) b_1_0_2_113 b_1_0_2_117

private theorem b_1_0_4_113 : bBlock color 1 4 113 = true := b_join (k := 3) (x := 113) b_1_0_3_113 b_1_0_3_121

private theorem b_1_0_5_97 : bBlock color 1 5 97 = true := b_join (k := 4) (x := 97) b_1_0_4_97 b_1_0_4_113

private theorem b_1_0_6_65 : bBlock color 1 6 65 = true := b_join (k := 5) (x := 65) b_1_0_5_65 b_1_0_5_97

private theorem b_1_0_7_1 : bBlock color 1 7 1 = true := b_join (k := 6) (x := 1) b_1_0_6_1 b_1_0_6_65

private theorem b_1_0_4_129 : bBlock color 1 4 129 = true := b_join (k := 3) (x := 129) b_1_0_3_129 b_1_0_3_137

private theorem b_1_0_4_145 : bBlock color 1 4 145 = true := b_join (k := 3) (x := 145) b_1_0_3_145 b_1_0_3_153

private theorem b_1_0_5_129 : bBlock color 1 5 129 = true := b_join (k := 4) (x := 129) b_1_0_4_129 b_1_0_4_145

private theorem b_1_0_4_161 : bBlock color 1 4 161 = true := b_join (k := 3) (x := 161) b_1_0_3_161 b_1_0_3_169

private theorem b_1_0_4_177 : bBlock color 1 4 177 = true := b_join (k := 3) (x := 177) b_1_0_3_177 b_1_0_3_185

private theorem b_1_0_5_161 : bBlock color 1 5 161 = true := b_join (k := 4) (x := 161) b_1_0_4_161 b_1_0_4_177

private theorem b_1_0_6_129 : bBlock color 1 6 129 = true := b_join (k := 5) (x := 129) b_1_0_5_129 b_1_0_5_161

private theorem b_1_0_5_193 : bBlock color 1 5 193 = true := b_join (k := 4) (x := 193) b_1_0_4_193 b_1_0_4_209

private theorem b_1_0_5_225 : bBlock color 1 5 225 = true := b_join (k := 4) (x := 225) b_1_0_4_225 b_1_0_4_241

private theorem b_1_0_6_193 : bBlock color 1 6 193 = true := b_join (k := 5) (x := 193) b_1_0_5_193 b_1_0_5_225

private theorem b_1_0_7_129 : bBlock color 1 7 129 = true := b_join (k := 6) (x := 129) b_1_0_6_129 b_1_0_6_193

private theorem b_1_0_8_1 : bBlock color 1 8 1 = true := b_join (k := 7) (x := 1) b_1_0_7_1 b_1_0_7_129

private theorem b_1_0_5_257 : bBlock color 1 5 257 = true := b_join (k := 4) (x := 257) b_1_0_4_257 b_1_0_4_273

private theorem b_1_0_5_289 : bBlock color 1 5 289 = true := b_join (k := 4) (x := 289) b_1_0_4_289 b_1_0_4_305

private theorem b_1_0_6_257 : bBlock color 1 6 257 = true := b_join (k := 5) (x := 257) b_1_0_5_257 b_1_0_5_289

private theorem b_1_0_6_321 : bBlock color 1 6 321 = true := b_join (k := 5) (x := 321) b_1_0_5_321 b_1_0_5_353

private theorem b_1_0_7_257 : bBlock color 1 7 257 = true := b_join (k := 6) (x := 257) b_1_0_6_257 b_1_0_6_321

private theorem b_1_0_6_385 : bBlock color 1 6 385 = true := b_join (k := 5) (x := 385) b_1_0_5_385 b_1_0_5_417

private theorem b_1_0_6_449 : bBlock color 1 6 449 = true := b_join (k := 5) (x := 449) b_1_0_5_449 b_1_0_5_481

private theorem b_1_0_7_385 : bBlock color 1 7 385 = true := b_join (k := 6) (x := 385) b_1_0_6_385 b_1_0_6_449

private theorem b_1_0_8_257 : bBlock color 1 8 257 = true := b_join (k := 7) (x := 257) b_1_0_7_257 b_1_0_7_385

private theorem b_1_0_9_1 : bBlock color 1 9 1 = true := b_join (k := 8) (x := 1) b_1_0_8_1 b_1_0_8_257

private theorem b_1_0_7_513 : bBlock color 1 7 513 = true := b_join (k := 6) (x := 513) b_1_0_6_513 b_1_0_6_577

private theorem b_1_0_7_641 : bBlock color 1 7 641 = true := b_join (k := 6) (x := 641) b_1_0_6_641 b_1_0_6_705

private theorem b_1_0_8_513 : bBlock color 1 8 513 = true := b_join (k := 7) (x := 513) b_1_0_7_513 b_1_0_7_641

private theorem b_1_0_7_769 : bBlock color 1 7 769 = true := b_join (k := 6) (x := 769) b_1_0_6_769 b_1_0_6_833

private theorem b_1_0_8_769 : bBlock color 1 8 769 = true := b_join (k := 7) (x := 769) b_1_0_7_769 b_1_0_7_897

private theorem b_1_0_9_513 : bBlock color 1 9 513 = true := b_join (k := 8) (x := 513) b_1_0_8_513 b_1_0_8_769

private theorem b_1_0_10_1 : bBlock color 1 10 1 = true := b_join (k := 9) (x := 1) b_1_0_9_1 b_1_0_9_513

private theorem b_1_0_8_1025 : bBlock color 1 8 1025 = true := b_join (k := 7) (x := 1025) b_1_0_7_1025 b_1_0_7_1153

private theorem b_1_0_9_1025 : bBlock color 1 9 1025 = true := b_join (k := 8) (x := 1025) b_1_0_8_1025 b_1_0_8_1281

private theorem b_1_0_9_1537 : bBlock color 1 9 1537 = true := b_join (k := 8) (x := 1537) b_1_0_8_1537 b_1_0_8_1793

private theorem b_1_0_10_1025 : bBlock color 1 10 1025 = true := b_join (k := 9) (x := 1025) b_1_0_9_1025 b_1_0_9_1537

private theorem b_1_0_11_1 : bBlock color 1 11 1 = true := b_join (k := 10) (x := 1) b_1_0_10_1 b_1_0_10_1025

private theorem b_1_0_10_2049 : bBlock color 1 10 2049 = true := b_join (k := 9) (x := 2049) b_1_0_9_2049 b_1_0_9_2561

private theorem b_1_0_11_2049 : bBlock color 1 11 2049 = true := b_join (k := 10) (x := 2049) b_1_0_10_2049 b_1_0_10_3073

private theorem b_1_0_12_1 : bBlock color 1 12 1 = true := b_join (k := 11) (x := 1) b_1_0_11_1 b_1_0_11_2049

private theorem c_0_0_0_1 : rowBlock 0 1 = true := row_leaf (c := 1) b_1_0_12_1

private theorem a_2_1_10_1 : aBlock 2 1 10 1 = true := a_join (k := 9) (x := 1) a_2_1_9_1 a_2_1_9_513

private theorem a_2_1_10_1025 : aBlock 2 1 10 1025 = true := a_join (k := 9) (x := 1025) a_2_1_9_1025 a_2_1_9_1537

private theorem a_2_1_11_1 : aBlock 2 1 11 1 = true := a_join (k := 10) (x := 1) a_2_1_10_1 a_2_1_10_1025

private theorem a_2_1_10_2049 : aBlock 2 1 10 2049 = true := a_join (k := 9) (x := 2049) a_2_1_9_2049 a_2_1_9_2561

private theorem a_2_1_10_3073 : aBlock 2 1 10 3073 = true := a_join (k := 9) (x := 3073) a_2_1_9_3073 a_2_1_9_3585

private theorem a_2_1_11_2049 : aBlock 2 1 11 2049 = true := a_join (k := 10) (x := 2049) a_2_1_10_2049 a_2_1_10_3073

private theorem a_2_1_12_1 : aBlock 2 1 12 1 = true := a_join (k := 11) (x := 1) a_2_1_11_1 a_2_1_11_2049

private theorem a_2_1_10_4097 : aBlock 2 1 10 4097 = true := a_join (k := 9) (x := 4097) a_2_1_9_4097 a_2_1_9_4609

private theorem a_2_1_10_5121 : aBlock 2 1 10 5121 = true := a_join (k := 9) (x := 5121) a_2_1_9_5121 a_2_1_9_5633

private theorem a_2_1_11_4097 : aBlock 2 1 11 4097 = true := a_join (k := 10) (x := 4097) a_2_1_10_4097 a_2_1_10_5121

private theorem a_2_1_10_6145 : aBlock 2 1 10 6145 = true := a_join (k := 9) (x := 6145) a_2_1_9_6145 a_2_1_9_6657

private theorem a_2_1_10_7169 : aBlock 2 1 10 7169 = true := a_join (k := 9) (x := 7169) a_2_1_9_7169 a_2_1_9_7681

private theorem a_2_1_11_6145 : aBlock 2 1 11 6145 = true := a_join (k := 10) (x := 6145) a_2_1_10_6145 a_2_1_10_7169

private theorem a_2_1_12_4097 : aBlock 2 1 12 4097 = true := a_join (k := 11) (x := 4097) a_2_1_11_4097 a_2_1_11_6145

private theorem a_2_1_13_1 : aBlock 2 1 13 1 = true := a_join (k := 12) (x := 1) a_2_1_12_1 a_2_1_12_4097

private theorem a_2_1_10_8193 : aBlock 2 1 10 8193 = true := a_join (k := 9) (x := 8193) a_2_1_9_8193 a_2_1_9_8705

private theorem a_2_1_10_9217 : aBlock 2 1 10 9217 = true := a_join (k := 9) (x := 9217) a_2_1_9_9217 a_2_1_9_9729

private theorem a_2_1_11_8193 : aBlock 2 1 11 8193 = true := a_join (k := 10) (x := 8193) a_2_1_10_8193 a_2_1_10_9217

private theorem a_2_1_10_10241 : aBlock 2 1 10 10241 = true := a_join (k := 9) (x := 10241) a_2_1_9_10241 a_2_1_9_10753

private theorem a_2_1_10_11265 : aBlock 2 1 10 11265 = true := a_join (k := 9) (x := 11265) a_2_1_9_11265 a_2_1_9_11777

private theorem a_2_1_11_10241 : aBlock 2 1 11 10241 = true := a_join (k := 10) (x := 10241) a_2_1_10_10241 a_2_1_10_11265

private theorem a_2_1_12_8193 : aBlock 2 1 12 8193 = true := a_join (k := 11) (x := 8193) a_2_1_11_8193 a_2_1_11_10241

private theorem a_2_1_10_12289 : aBlock 2 1 10 12289 = true := a_join (k := 9) (x := 12289) a_2_1_9_12289 a_2_1_9_12801

private theorem a_2_1_10_13313 : aBlock 2 1 10 13313 = true := a_join (k := 9) (x := 13313) a_2_1_9_13313 a_2_1_9_13825

private theorem a_2_1_11_12289 : aBlock 2 1 11 12289 = true := a_join (k := 10) (x := 12289) a_2_1_10_12289 a_2_1_10_13313

private theorem a_2_1_12_12289 : aBlock 2 1 12 12289 = true := a_join (k := 11) (x := 12289) a_2_1_11_12289 a_2_1_11_14337

private theorem a_2_1_13_8193 : aBlock 2 1 13 8193 = true := a_join (k := 12) (x := 8193) a_2_1_12_8193 a_2_1_12_12289

private theorem a_2_1_14_1 : aBlock 2 1 14 1 = true := a_join (k := 13) (x := 1) a_2_1_13_1 a_2_1_13_8193

private theorem a_2_1_15_1 : aBlock 2 1 15 1 = true := a_join (k := 14) (x := 1) a_2_1_14_1 a_2_1_14_16385

private theorem a_2_1_16_1 : aBlock 2 1 16 1 = true := a_join (k := 15) (x := 1) a_2_1_15_1 a_2_1_15_32769

private theorem b_2_0_0_1 : bBlock color 2 0 1 = true := b_leaf a_2_1_16_1

private theorem a_2_2_10_1 : aBlock 2 2 10 1 = true := a_join (k := 9) (x := 1) a_2_2_9_1 a_2_2_9_513

private theorem a_2_2_10_1025 : aBlock 2 2 10 1025 = true := a_join (k := 9) (x := 1025) a_2_2_9_1025 a_2_2_9_1537

private theorem a_2_2_11_1 : aBlock 2 2 11 1 = true := a_join (k := 10) (x := 1) a_2_2_10_1 a_2_2_10_1025

private theorem a_2_2_10_2049 : aBlock 2 2 10 2049 = true := a_join (k := 9) (x := 2049) a_2_2_9_2049 a_2_2_9_2561

private theorem a_2_2_10_3073 : aBlock 2 2 10 3073 = true := a_join (k := 9) (x := 3073) a_2_2_9_3073 a_2_2_9_3585

private theorem a_2_2_11_2049 : aBlock 2 2 11 2049 = true := a_join (k := 10) (x := 2049) a_2_2_10_2049 a_2_2_10_3073

private theorem a_2_2_12_1 : aBlock 2 2 12 1 = true := a_join (k := 11) (x := 1) a_2_2_11_1 a_2_2_11_2049

private theorem a_2_2_10_4097 : aBlock 2 2 10 4097 = true := a_join (k := 9) (x := 4097) a_2_2_9_4097 a_2_2_9_4609

private theorem a_2_2_10_5121 : aBlock 2 2 10 5121 = true := a_join (k := 9) (x := 5121) a_2_2_9_5121 a_2_2_9_5633

private theorem a_2_2_11_4097 : aBlock 2 2 11 4097 = true := a_join (k := 10) (x := 4097) a_2_2_10_4097 a_2_2_10_5121

private theorem a_2_2_12_4097 : aBlock 2 2 12 4097 = true := a_join (k := 11) (x := 4097) a_2_2_11_4097 a_2_2_11_6145

private theorem a_2_2_13_1 : aBlock 2 2 13 1 = true := a_join (k := 12) (x := 1) a_2_2_12_1 a_2_2_12_4097

private theorem a_2_2_14_1 : aBlock 2 2 14 1 = true := a_join (k := 13) (x := 1) a_2_2_13_1 a_2_2_13_8193

private theorem a_2_2_15_1 : aBlock 2 2 15 1 = true := a_join (k := 14) (x := 1) a_2_2_14_1 a_2_2_14_16385

private theorem a_2_2_16_1 : aBlock 2 2 16 1 = true := a_join (k := 15) (x := 1) a_2_2_15_1 a_2_2_15_32769

private theorem b_2_0_0_2 : bBlock color 2 0 2 = true := b_leaf a_2_2_16_1

private theorem b_2_0_1_1 : bBlock color 2 1 1 = true := b_join (k := 0) (x := 1) b_2_0_0_1 b_2_0_0_2

private theorem a_2_3_10_1 : aBlock 2 3 10 1 = true := a_join (k := 9) (x := 1) a_2_3_9_1 a_2_3_9_513

private theorem a_2_3_10_1025 : aBlock 2 3 10 1025 = true := a_join (k := 9) (x := 1025) a_2_3_9_1025 a_2_3_9_1537

private theorem a_2_3_11_1 : aBlock 2 3 11 1 = true := a_join (k := 10) (x := 1) a_2_3_10_1 a_2_3_10_1025

private theorem a_2_3_10_2049 : aBlock 2 3 10 2049 = true := a_join (k := 9) (x := 2049) a_2_3_9_2049 a_2_3_9_2561

private theorem a_2_3_11_2049 : aBlock 2 3 11 2049 = true := a_join (k := 10) (x := 2049) a_2_3_10_2049 a_2_3_10_3073

private theorem a_2_3_12_1 : aBlock 2 3 12 1 = true := a_join (k := 11) (x := 1) a_2_3_11_1 a_2_3_11_2049

private theorem a_2_3_13_1 : aBlock 2 3 13 1 = true := a_join (k := 12) (x := 1) a_2_3_12_1 a_2_3_12_4097

private theorem a_2_3_14_1 : aBlock 2 3 14 1 = true := a_join (k := 13) (x := 1) a_2_3_13_1 a_2_3_13_8193

private theorem a_2_3_15_1 : aBlock 2 3 15 1 = true := a_join (k := 14) (x := 1) a_2_3_14_1 a_2_3_14_16385

private theorem a_2_3_16_1 : aBlock 2 3 16 1 = true := a_join (k := 15) (x := 1) a_2_3_15_1 a_2_3_15_32769

private theorem b_2_0_0_3 : bBlock color 2 0 3 = true := b_leaf a_2_3_16_1

private theorem a_2_4_10_1 : aBlock 2 4 10 1 = true := a_join (k := 9) (x := 1) a_2_4_9_1 a_2_4_9_513

private theorem a_2_4_10_1025 : aBlock 2 4 10 1025 = true := a_join (k := 9) (x := 1025) a_2_4_9_1025 a_2_4_9_1537

private theorem a_2_4_11_1 : aBlock 2 4 11 1 = true := a_join (k := 10) (x := 1) a_2_4_10_1 a_2_4_10_1025

private theorem a_2_4_12_1 : aBlock 2 4 12 1 = true := a_join (k := 11) (x := 1) a_2_4_11_1 a_2_4_11_2049

private theorem a_2_4_13_1 : aBlock 2 4 13 1 = true := a_join (k := 12) (x := 1) a_2_4_12_1 a_2_4_12_4097

private theorem a_2_4_14_1 : aBlock 2 4 14 1 = true := a_join (k := 13) (x := 1) a_2_4_13_1 a_2_4_13_8193

private theorem a_2_4_15_1 : aBlock 2 4 15 1 = true := a_join (k := 14) (x := 1) a_2_4_14_1 a_2_4_14_16385

private theorem a_2_4_16_1 : aBlock 2 4 16 1 = true := a_join (k := 15) (x := 1) a_2_4_15_1 a_2_4_15_32769

private theorem b_2_0_0_4 : bBlock color 2 0 4 = true := b_leaf a_2_4_16_1

private theorem b_2_0_1_3 : bBlock color 2 1 3 = true := b_join (k := 0) (x := 3) b_2_0_0_3 b_2_0_0_4

private theorem b_2_0_2_1 : bBlock color 2 2 1 = true := b_join (k := 1) (x := 1) b_2_0_1_1 b_2_0_1_3

private theorem a_2_5_10_1 : aBlock 2 5 10 1 = true := a_join (k := 9) (x := 1) a_2_5_9_1 a_2_5_9_513

private theorem a_2_5_10_1025 : aBlock 2 5 10 1025 = true := a_join (k := 9) (x := 1025) a_2_5_9_1025 a_2_5_9_1537

private theorem a_2_5_11_1 : aBlock 2 5 11 1 = true := a_join (k := 10) (x := 1) a_2_5_10_1 a_2_5_10_1025

private theorem a_2_5_12_1 : aBlock 2 5 12 1 = true := a_join (k := 11) (x := 1) a_2_5_11_1 a_2_5_11_2049

private theorem a_2_5_13_1 : aBlock 2 5 13 1 = true := a_join (k := 12) (x := 1) a_2_5_12_1 a_2_5_12_4097

private theorem a_2_5_14_1 : aBlock 2 5 14 1 = true := a_join (k := 13) (x := 1) a_2_5_13_1 a_2_5_13_8193

private theorem a_2_5_15_1 : aBlock 2 5 15 1 = true := a_join (k := 14) (x := 1) a_2_5_14_1 a_2_5_14_16385

private theorem a_2_5_16_1 : aBlock 2 5 16 1 = true := a_join (k := 15) (x := 1) a_2_5_15_1 a_2_5_15_32769

private theorem b_2_0_0_5 : bBlock color 2 0 5 = true := b_leaf a_2_5_16_1

private theorem a_2_6_10_1 : aBlock 2 6 10 1 = true := a_join (k := 9) (x := 1) a_2_6_9_1 a_2_6_9_513

private theorem a_2_6_11_1 : aBlock 2 6 11 1 = true := a_join (k := 10) (x := 1) a_2_6_10_1 a_2_6_10_1025

private theorem a_2_6_12_1 : aBlock 2 6 12 1 = true := a_join (k := 11) (x := 1) a_2_6_11_1 a_2_6_11_2049

private theorem a_2_6_13_1 : aBlock 2 6 13 1 = true := a_join (k := 12) (x := 1) a_2_6_12_1 a_2_6_12_4097

private theorem a_2_6_14_1 : aBlock 2 6 14 1 = true := a_join (k := 13) (x := 1) a_2_6_13_1 a_2_6_13_8193

private theorem a_2_6_15_1 : aBlock 2 6 15 1 = true := a_join (k := 14) (x := 1) a_2_6_14_1 a_2_6_14_16385

private theorem a_2_6_16_1 : aBlock 2 6 16 1 = true := a_join (k := 15) (x := 1) a_2_6_15_1 a_2_6_15_32769

private theorem b_2_0_0_6 : bBlock color 2 0 6 = true := b_leaf a_2_6_16_1

private theorem b_2_0_1_5 : bBlock color 2 1 5 = true := b_join (k := 0) (x := 5) b_2_0_0_5 b_2_0_0_6

private theorem a_2_7_10_1 : aBlock 2 7 10 1 = true := a_join (k := 9) (x := 1) a_2_7_9_1 a_2_7_9_513

private theorem a_2_7_11_1 : aBlock 2 7 11 1 = true := a_join (k := 10) (x := 1) a_2_7_10_1 a_2_7_10_1025

private theorem a_2_7_12_1 : aBlock 2 7 12 1 = true := a_join (k := 11) (x := 1) a_2_7_11_1 a_2_7_11_2049

private theorem a_2_7_13_1 : aBlock 2 7 13 1 = true := a_join (k := 12) (x := 1) a_2_7_12_1 a_2_7_12_4097

private theorem a_2_7_14_1 : aBlock 2 7 14 1 = true := a_join (k := 13) (x := 1) a_2_7_13_1 a_2_7_13_8193

private theorem a_2_7_15_1 : aBlock 2 7 15 1 = true := a_join (k := 14) (x := 1) a_2_7_14_1 a_2_7_14_16385

private theorem a_2_7_16_1 : aBlock 2 7 16 1 = true := a_join (k := 15) (x := 1) a_2_7_15_1 a_2_7_15_32769

private theorem b_2_0_0_7 : bBlock color 2 0 7 = true := b_leaf a_2_7_16_1

private theorem a_2_8_10_1 : aBlock 2 8 10 1 = true := a_join (k := 9) (x := 1) a_2_8_9_1 a_2_8_9_513

private theorem a_2_8_11_1 : aBlock 2 8 11 1 = true := a_join (k := 10) (x := 1) a_2_8_10_1 a_2_8_10_1025

private theorem a_2_8_12_1 : aBlock 2 8 12 1 = true := a_join (k := 11) (x := 1) a_2_8_11_1 a_2_8_11_2049

private theorem a_2_8_13_1 : aBlock 2 8 13 1 = true := a_join (k := 12) (x := 1) a_2_8_12_1 a_2_8_12_4097

private theorem a_2_8_14_1 : aBlock 2 8 14 1 = true := a_join (k := 13) (x := 1) a_2_8_13_1 a_2_8_13_8193

private theorem a_2_8_15_1 : aBlock 2 8 15 1 = true := a_join (k := 14) (x := 1) a_2_8_14_1 a_2_8_14_16385

private theorem a_2_8_16_1 : aBlock 2 8 16 1 = true := a_join (k := 15) (x := 1) a_2_8_15_1 a_2_8_15_32769

private theorem b_2_0_0_8 : bBlock color 2 0 8 = true := b_leaf a_2_8_16_1

private theorem b_2_0_1_7 : bBlock color 2 1 7 = true := b_join (k := 0) (x := 7) b_2_0_0_7 b_2_0_0_8

private theorem b_2_0_2_5 : bBlock color 2 2 5 = true := b_join (k := 1) (x := 5) b_2_0_1_5 b_2_0_1_7

private theorem b_2_0_3_1 : bBlock color 2 3 1 = true := b_join (k := 2) (x := 1) b_2_0_2_1 b_2_0_2_5

private theorem a_2_9_10_1 : aBlock 2 9 10 1 = true := a_join (k := 9) (x := 1) a_2_9_9_1 a_2_9_9_513

private theorem a_2_9_11_1 : aBlock 2 9 11 1 = true := a_join (k := 10) (x := 1) a_2_9_10_1 a_2_9_10_1025

private theorem a_2_9_12_1 : aBlock 2 9 12 1 = true := a_join (k := 11) (x := 1) a_2_9_11_1 a_2_9_11_2049

private theorem a_2_9_13_1 : aBlock 2 9 13 1 = true := a_join (k := 12) (x := 1) a_2_9_12_1 a_2_9_12_4097

private theorem a_2_9_14_1 : aBlock 2 9 14 1 = true := a_join (k := 13) (x := 1) a_2_9_13_1 a_2_9_13_8193

private theorem a_2_9_15_1 : aBlock 2 9 15 1 = true := a_join (k := 14) (x := 1) a_2_9_14_1 a_2_9_14_16385

private theorem a_2_9_16_1 : aBlock 2 9 16 1 = true := a_join (k := 15) (x := 1) a_2_9_15_1 a_2_9_15_32769

private theorem b_2_0_0_9 : bBlock color 2 0 9 = true := b_leaf a_2_9_16_1

private theorem a_2_10_10_1 : aBlock 2 10 10 1 = true := a_join (k := 9) (x := 1) a_2_10_9_1 a_2_10_9_513

private theorem a_2_10_11_1 : aBlock 2 10 11 1 = true := a_join (k := 10) (x := 1) a_2_10_10_1 a_2_10_10_1025

private theorem a_2_10_12_1 : aBlock 2 10 12 1 = true := a_join (k := 11) (x := 1) a_2_10_11_1 a_2_10_11_2049

private theorem a_2_10_13_1 : aBlock 2 10 13 1 = true := a_join (k := 12) (x := 1) a_2_10_12_1 a_2_10_12_4097

private theorem a_2_10_14_1 : aBlock 2 10 14 1 = true := a_join (k := 13) (x := 1) a_2_10_13_1 a_2_10_13_8193

private theorem a_2_10_15_1 : aBlock 2 10 15 1 = true := a_join (k := 14) (x := 1) a_2_10_14_1 a_2_10_14_16385

private theorem a_2_10_16_1 : aBlock 2 10 16 1 = true := a_join (k := 15) (x := 1) a_2_10_15_1 a_2_10_15_32769

private theorem b_2_0_0_10 : bBlock color 2 0 10 = true := b_leaf a_2_10_16_1

private theorem b_2_0_1_9 : bBlock color 2 1 9 = true := b_join (k := 0) (x := 9) b_2_0_0_9 b_2_0_0_10

private theorem b_2_0_1_11 : bBlock color 2 1 11 = true := b_join (k := 0) (x := 11) b_2_0_0_11 b_2_0_0_12

private theorem b_2_0_2_9 : bBlock color 2 2 9 = true := b_join (k := 1) (x := 9) b_2_0_1_9 b_2_0_1_11

private theorem b_2_0_1_13 : bBlock color 2 1 13 = true := b_join (k := 0) (x := 13) b_2_0_0_13 b_2_0_0_14

private theorem b_2_0_1_15 : bBlock color 2 1 15 = true := b_join (k := 0) (x := 15) b_2_0_0_15 b_2_0_0_16

private theorem b_2_0_2_13 : bBlock color 2 2 13 = true := b_join (k := 1) (x := 13) b_2_0_1_13 b_2_0_1_15

private theorem b_2_0_3_9 : bBlock color 2 3 9 = true := b_join (k := 2) (x := 9) b_2_0_2_9 b_2_0_2_13

private theorem b_2_0_4_1 : bBlock color 2 4 1 = true := b_join (k := 3) (x := 1) b_2_0_3_1 b_2_0_3_9

private theorem b_2_0_1_17 : bBlock color 2 1 17 = true := b_join (k := 0) (x := 17) b_2_0_0_17 b_2_0_0_18

private theorem b_2_0_2_17 : bBlock color 2 2 17 = true := b_join (k := 1) (x := 17) b_2_0_1_17 b_2_0_1_19

private theorem b_2_0_2_21 : bBlock color 2 2 21 = true := b_join (k := 1) (x := 21) b_2_0_1_21 b_2_0_1_23

private theorem b_2_0_3_17 : bBlock color 2 3 17 = true := b_join (k := 2) (x := 17) b_2_0_2_17 b_2_0_2_21

private theorem b_2_0_2_25 : bBlock color 2 2 25 = true := b_join (k := 1) (x := 25) b_2_0_1_25 b_2_0_1_27

private theorem b_2_0_3_25 : bBlock color 2 3 25 = true := b_join (k := 2) (x := 25) b_2_0_2_25 b_2_0_2_29

private theorem b_2_0_4_17 : bBlock color 2 4 17 = true := b_join (k := 3) (x := 17) b_2_0_3_17 b_2_0_3_25

private theorem b_2_0_5_1 : bBlock color 2 5 1 = true := b_join (k := 4) (x := 1) b_2_0_4_1 b_2_0_4_17

private theorem b_2_0_3_33 : bBlock color 2 3 33 = true := b_join (k := 2) (x := 33) b_2_0_2_33 b_2_0_2_37

private theorem b_2_0_3_41 : bBlock color 2 3 41 = true := b_join (k := 2) (x := 41) b_2_0_2_41 b_2_0_2_45

private theorem b_2_0_4_33 : bBlock color 2 4 33 = true := b_join (k := 3) (x := 33) b_2_0_3_33 b_2_0_3_41

private theorem b_2_0_4_49 : bBlock color 2 4 49 = true := b_join (k := 3) (x := 49) b_2_0_3_49 b_2_0_3_57

private theorem b_2_0_5_33 : bBlock color 2 5 33 = true := b_join (k := 4) (x := 33) b_2_0_4_33 b_2_0_4_49

private theorem b_2_0_6_1 : bBlock color 2 6 1 = true := b_join (k := 5) (x := 1) b_2_0_5_1 b_2_0_5_33

private theorem b_2_0_4_65 : bBlock color 2 4 65 = true := b_join (k := 3) (x := 65) b_2_0_3_65 b_2_0_3_73

private theorem b_2_0_5_65 : bBlock color 2 5 65 = true := b_join (k := 4) (x := 65) b_2_0_4_65 b_2_0_4_81

private theorem b_2_0_5_97 : bBlock color 2 5 97 = true := b_join (k := 4) (x := 97) b_2_0_4_97 b_2_0_4_113

private theorem b_2_0_6_65 : bBlock color 2 6 65 = true := b_join (k := 5) (x := 65) b_2_0_5_65 b_2_0_5_97

private theorem b_2_0_7_1 : bBlock color 2 7 1 = true := b_join (k := 6) (x := 1) b_2_0_6_1 b_2_0_6_65

private theorem b_2_0_6_129 : bBlock color 2 6 129 = true := b_join (k := 5) (x := 129) b_2_0_5_129 b_2_0_5_161

private theorem b_2_0_6_193 : bBlock color 2 6 193 = true := b_join (k := 5) (x := 193) b_2_0_5_193 b_2_0_5_225

private theorem b_2_0_7_129 : bBlock color 2 7 129 = true := b_join (k := 6) (x := 129) b_2_0_6_129 b_2_0_6_193

private theorem b_2_0_8_1 : bBlock color 2 8 1 = true := b_join (k := 7) (x := 1) b_2_0_7_1 b_2_0_7_129

private theorem b_2_0_7_257 : bBlock color 2 7 257 = true := b_join (k := 6) (x := 257) b_2_0_6_257 b_2_0_6_321

private theorem b_2_0_8_257 : bBlock color 2 8 257 = true := b_join (k := 7) (x := 257) b_2_0_7_257 b_2_0_7_385

private theorem b_2_0_9_1 : bBlock color 2 9 1 = true := b_join (k := 8) (x := 1) b_2_0_8_1 b_2_0_8_257

private theorem b_2_0_9_513 : bBlock color 2 9 513 = true := b_join (k := 8) (x := 513) b_2_0_8_513 b_2_0_8_769

private theorem b_2_0_10_1 : bBlock color 2 10 1 = true := b_join (k := 9) (x := 1) b_2_0_9_1 b_2_0_9_513

private theorem b_2_0_11_1 : bBlock color 2 11 1 = true := b_join (k := 10) (x := 1) b_2_0_10_1 b_2_0_10_1025

private theorem b_2_0_12_1 : bBlock color 2 12 1 = true := b_join (k := 11) (x := 1) b_2_0_11_1 b_2_0_11_2049

private theorem c_0_0_0_2 : rowBlock 0 2 = true := row_leaf (c := 2) b_2_0_12_1

private theorem c_0_0_1_1 : rowBlock 1 1 = true := rows_combine (k := 0) (x := 1) c_0_0_0_1 c_0_0_0_2

private theorem a_3_1_10_1 : aBlock 3 1 10 1 = true := a_join (k := 9) (x := 1) a_3_1_9_1 a_3_1_9_513

private theorem a_3_1_10_1025 : aBlock 3 1 10 1025 = true := a_join (k := 9) (x := 1025) a_3_1_9_1025 a_3_1_9_1537

private theorem a_3_1_11_1 : aBlock 3 1 11 1 = true := a_join (k := 10) (x := 1) a_3_1_10_1 a_3_1_10_1025

private theorem a_3_1_10_2049 : aBlock 3 1 10 2049 = true := a_join (k := 9) (x := 2049) a_3_1_9_2049 a_3_1_9_2561

private theorem a_3_1_10_3073 : aBlock 3 1 10 3073 = true := a_join (k := 9) (x := 3073) a_3_1_9_3073 a_3_1_9_3585

private theorem a_3_1_11_2049 : aBlock 3 1 11 2049 = true := a_join (k := 10) (x := 2049) a_3_1_10_2049 a_3_1_10_3073

private theorem a_3_1_12_1 : aBlock 3 1 12 1 = true := a_join (k := 11) (x := 1) a_3_1_11_1 a_3_1_11_2049

private theorem a_3_1_10_4097 : aBlock 3 1 10 4097 = true := a_join (k := 9) (x := 4097) a_3_1_9_4097 a_3_1_9_4609

private theorem a_3_1_10_5121 : aBlock 3 1 10 5121 = true := a_join (k := 9) (x := 5121) a_3_1_9_5121 a_3_1_9_5633

private theorem a_3_1_11_4097 : aBlock 3 1 11 4097 = true := a_join (k := 10) (x := 4097) a_3_1_10_4097 a_3_1_10_5121

private theorem a_3_1_10_6145 : aBlock 3 1 10 6145 = true := a_join (k := 9) (x := 6145) a_3_1_9_6145 a_3_1_9_6657

private theorem a_3_1_11_6145 : aBlock 3 1 11 6145 = true := a_join (k := 10) (x := 6145) a_3_1_10_6145 a_3_1_10_7169

private theorem a_3_1_12_4097 : aBlock 3 1 12 4097 = true := a_join (k := 11) (x := 4097) a_3_1_11_4097 a_3_1_11_6145

private theorem a_3_1_13_1 : aBlock 3 1 13 1 = true := a_join (k := 12) (x := 1) a_3_1_12_1 a_3_1_12_4097

private theorem a_3_1_14_1 : aBlock 3 1 14 1 = true := a_join (k := 13) (x := 1) a_3_1_13_1 a_3_1_13_8193

private theorem a_3_1_15_1 : aBlock 3 1 15 1 = true := a_join (k := 14) (x := 1) a_3_1_14_1 a_3_1_14_16385

private theorem a_3_1_16_1 : aBlock 3 1 16 1 = true := a_join (k := 15) (x := 1) a_3_1_15_1 a_3_1_15_32769

private theorem b_3_0_0_1 : bBlock color 3 0 1 = true := b_leaf a_3_1_16_1

private theorem a_3_2_10_1 : aBlock 3 2 10 1 = true := a_join (k := 9) (x := 1) a_3_2_9_1 a_3_2_9_513

private theorem a_3_2_10_1025 : aBlock 3 2 10 1025 = true := a_join (k := 9) (x := 1025) a_3_2_9_1025 a_3_2_9_1537

private theorem a_3_2_11_1 : aBlock 3 2 11 1 = true := a_join (k := 10) (x := 1) a_3_2_10_1 a_3_2_10_1025

private theorem a_3_2_10_2049 : aBlock 3 2 10 2049 = true := a_join (k := 9) (x := 2049) a_3_2_9_2049 a_3_2_9_2561

private theorem a_3_2_11_2049 : aBlock 3 2 11 2049 = true := a_join (k := 10) (x := 2049) a_3_2_10_2049 a_3_2_10_3073

private theorem a_3_2_12_1 : aBlock 3 2 12 1 = true := a_join (k := 11) (x := 1) a_3_2_11_1 a_3_2_11_2049

private theorem a_3_2_13_1 : aBlock 3 2 13 1 = true := a_join (k := 12) (x := 1) a_3_2_12_1 a_3_2_12_4097

private theorem a_3_2_14_1 : aBlock 3 2 14 1 = true := a_join (k := 13) (x := 1) a_3_2_13_1 a_3_2_13_8193

private theorem a_3_2_15_1 : aBlock 3 2 15 1 = true := a_join (k := 14) (x := 1) a_3_2_14_1 a_3_2_14_16385

private theorem a_3_2_16_1 : aBlock 3 2 16 1 = true := a_join (k := 15) (x := 1) a_3_2_15_1 a_3_2_15_32769

private theorem b_3_0_0_2 : bBlock color 3 0 2 = true := b_leaf a_3_2_16_1

private theorem b_3_0_1_1 : bBlock color 3 1 1 = true := b_join (k := 0) (x := 1) b_3_0_0_1 b_3_0_0_2

private theorem a_3_3_10_1 : aBlock 3 3 10 1 = true := a_join (k := 9) (x := 1) a_3_3_9_1 a_3_3_9_513

private theorem a_3_3_10_1025 : aBlock 3 3 10 1025 = true := a_join (k := 9) (x := 1025) a_3_3_9_1025 a_3_3_9_1537

private theorem a_3_3_11_1 : aBlock 3 3 11 1 = true := a_join (k := 10) (x := 1) a_3_3_10_1 a_3_3_10_1025

private theorem a_3_3_12_1 : aBlock 3 3 12 1 = true := a_join (k := 11) (x := 1) a_3_3_11_1 a_3_3_11_2049

private theorem a_3_3_13_1 : aBlock 3 3 13 1 = true := a_join (k := 12) (x := 1) a_3_3_12_1 a_3_3_12_4097

private theorem a_3_3_14_1 : aBlock 3 3 14 1 = true := a_join (k := 13) (x := 1) a_3_3_13_1 a_3_3_13_8193

private theorem a_3_3_15_1 : aBlock 3 3 15 1 = true := a_join (k := 14) (x := 1) a_3_3_14_1 a_3_3_14_16385

private theorem a_3_3_16_1 : aBlock 3 3 16 1 = true := a_join (k := 15) (x := 1) a_3_3_15_1 a_3_3_15_32769

private theorem b_3_0_0_3 : bBlock color 3 0 3 = true := b_leaf a_3_3_16_1

private theorem a_3_4_10_1 : aBlock 3 4 10 1 = true := a_join (k := 9) (x := 1) a_3_4_9_1 a_3_4_9_513

private theorem a_3_4_11_1 : aBlock 3 4 11 1 = true := a_join (k := 10) (x := 1) a_3_4_10_1 a_3_4_10_1025

private theorem a_3_4_12_1 : aBlock 3 4 12 1 = true := a_join (k := 11) (x := 1) a_3_4_11_1 a_3_4_11_2049

private theorem a_3_4_13_1 : aBlock 3 4 13 1 = true := a_join (k := 12) (x := 1) a_3_4_12_1 a_3_4_12_4097

private theorem a_3_4_14_1 : aBlock 3 4 14 1 = true := a_join (k := 13) (x := 1) a_3_4_13_1 a_3_4_13_8193

private theorem a_3_4_15_1 : aBlock 3 4 15 1 = true := a_join (k := 14) (x := 1) a_3_4_14_1 a_3_4_14_16385

private theorem a_3_4_16_1 : aBlock 3 4 16 1 = true := a_join (k := 15) (x := 1) a_3_4_15_1 a_3_4_15_32769

private theorem b_3_0_0_4 : bBlock color 3 0 4 = true := b_leaf a_3_4_16_1

private theorem b_3_0_1_3 : bBlock color 3 1 3 = true := b_join (k := 0) (x := 3) b_3_0_0_3 b_3_0_0_4

private theorem b_3_0_2_1 : bBlock color 3 2 1 = true := b_join (k := 1) (x := 1) b_3_0_1_1 b_3_0_1_3

private theorem a_3_5_10_1 : aBlock 3 5 10 1 = true := a_join (k := 9) (x := 1) a_3_5_9_1 a_3_5_9_513

private theorem a_3_5_11_1 : aBlock 3 5 11 1 = true := a_join (k := 10) (x := 1) a_3_5_10_1 a_3_5_10_1025

private theorem a_3_5_12_1 : aBlock 3 5 12 1 = true := a_join (k := 11) (x := 1) a_3_5_11_1 a_3_5_11_2049

private theorem a_3_5_13_1 : aBlock 3 5 13 1 = true := a_join (k := 12) (x := 1) a_3_5_12_1 a_3_5_12_4097

private theorem a_3_5_14_1 : aBlock 3 5 14 1 = true := a_join (k := 13) (x := 1) a_3_5_13_1 a_3_5_13_8193

private theorem a_3_5_15_1 : aBlock 3 5 15 1 = true := a_join (k := 14) (x := 1) a_3_5_14_1 a_3_5_14_16385

private theorem a_3_5_16_1 : aBlock 3 5 16 1 = true := a_join (k := 15) (x := 1) a_3_5_15_1 a_3_5_15_32769

private theorem b_3_0_0_5 : bBlock color 3 0 5 = true := b_leaf a_3_5_16_1

private theorem a_3_6_10_1 : aBlock 3 6 10 1 = true := a_join (k := 9) (x := 1) a_3_6_9_1 a_3_6_9_513

private theorem a_3_6_11_1 : aBlock 3 6 11 1 = true := a_join (k := 10) (x := 1) a_3_6_10_1 a_3_6_10_1025

private theorem a_3_6_12_1 : aBlock 3 6 12 1 = true := a_join (k := 11) (x := 1) a_3_6_11_1 a_3_6_11_2049

private theorem a_3_6_13_1 : aBlock 3 6 13 1 = true := a_join (k := 12) (x := 1) a_3_6_12_1 a_3_6_12_4097

private theorem a_3_6_14_1 : aBlock 3 6 14 1 = true := a_join (k := 13) (x := 1) a_3_6_13_1 a_3_6_13_8193

private theorem a_3_6_15_1 : aBlock 3 6 15 1 = true := a_join (k := 14) (x := 1) a_3_6_14_1 a_3_6_14_16385

private theorem a_3_6_16_1 : aBlock 3 6 16 1 = true := a_join (k := 15) (x := 1) a_3_6_15_1 a_3_6_15_32769

private theorem b_3_0_0_6 : bBlock color 3 0 6 = true := b_leaf a_3_6_16_1

private theorem b_3_0_1_5 : bBlock color 3 1 5 = true := b_join (k := 0) (x := 5) b_3_0_0_5 b_3_0_0_6

private theorem b_3_0_1_7 : bBlock color 3 1 7 = true := b_join (k := 0) (x := 7) b_3_0_0_7 b_3_0_0_8

private theorem b_3_0_2_5 : bBlock color 3 2 5 = true := b_join (k := 1) (x := 5) b_3_0_1_5 b_3_0_1_7

private theorem b_3_0_3_1 : bBlock color 3 3 1 = true := b_join (k := 2) (x := 1) b_3_0_2_1 b_3_0_2_5

private theorem b_3_0_1_9 : bBlock color 3 1 9 = true := b_join (k := 0) (x := 9) b_3_0_0_9 b_3_0_0_10

private theorem b_3_0_2_9 : bBlock color 3 2 9 = true := b_join (k := 1) (x := 9) b_3_0_1_9 b_3_0_1_11

private theorem b_3_0_2_13 : bBlock color 3 2 13 = true := b_join (k := 1) (x := 13) b_3_0_1_13 b_3_0_1_15

private theorem b_3_0_3_9 : bBlock color 3 3 9 = true := b_join (k := 2) (x := 9) b_3_0_2_9 b_3_0_2_13

private theorem b_3_0_4_1 : bBlock color 3 4 1 = true := b_join (k := 3) (x := 1) b_3_0_3_1 b_3_0_3_9

private theorem b_3_0_3_17 : bBlock color 3 3 17 = true := b_join (k := 2) (x := 17) b_3_0_2_17 b_3_0_2_21

private theorem b_3_0_3_25 : bBlock color 3 3 25 = true := b_join (k := 2) (x := 25) b_3_0_2_25 b_3_0_2_29

private theorem b_3_0_4_17 : bBlock color 3 4 17 = true := b_join (k := 3) (x := 17) b_3_0_3_17 b_3_0_3_25

private theorem b_3_0_5_1 : bBlock color 3 5 1 = true := b_join (k := 4) (x := 1) b_3_0_4_1 b_3_0_4_17

private theorem b_3_0_4_33 : bBlock color 3 4 33 = true := b_join (k := 3) (x := 33) b_3_0_3_33 b_3_0_3_41

private theorem b_3_0_5_33 : bBlock color 3 5 33 = true := b_join (k := 4) (x := 33) b_3_0_4_33 b_3_0_4_49

private theorem b_3_0_6_1 : bBlock color 3 6 1 = true := b_join (k := 5) (x := 1) b_3_0_5_1 b_3_0_5_33

private theorem b_3_0_5_65 : bBlock color 3 5 65 = true := b_join (k := 4) (x := 65) b_3_0_4_65 b_3_0_4_81

private theorem b_3_0_6_65 : bBlock color 3 6 65 = true := b_join (k := 5) (x := 65) b_3_0_5_65 b_3_0_5_97

private theorem b_3_0_7_1 : bBlock color 3 7 1 = true := b_join (k := 6) (x := 1) b_3_0_6_1 b_3_0_6_65

private theorem b_3_0_7_129 : bBlock color 3 7 129 = true := b_join (k := 6) (x := 129) b_3_0_6_129 b_3_0_6_193

private theorem b_3_0_8_1 : bBlock color 3 8 1 = true := b_join (k := 7) (x := 1) b_3_0_7_1 b_3_0_7_129

private theorem b_3_0_9_1 : bBlock color 3 9 1 = true := b_join (k := 8) (x := 1) b_3_0_8_1 b_3_0_8_257

private theorem b_3_0_10_1 : bBlock color 3 10 1 = true := b_join (k := 9) (x := 1) b_3_0_9_1 b_3_0_9_513

private theorem b_3_0_11_1 : bBlock color 3 11 1 = true := b_join (k := 10) (x := 1) b_3_0_10_1 b_3_0_10_1025

private theorem b_3_0_12_1 : bBlock color 3 12 1 = true := b_join (k := 11) (x := 1) b_3_0_11_1 b_3_0_11_2049

private theorem c_0_0_0_3 : rowBlock 0 3 = true := row_leaf (c := 3) b_3_0_12_1

private theorem a_4_1_10_1 : aBlock 4 1 10 1 = true := a_join (k := 9) (x := 1) a_4_1_9_1 a_4_1_9_513

private theorem a_4_1_10_1025 : aBlock 4 1 10 1025 = true := a_join (k := 9) (x := 1025) a_4_1_9_1025 a_4_1_9_1537

private theorem a_4_1_11_1 : aBlock 4 1 11 1 = true := a_join (k := 10) (x := 1) a_4_1_10_1 a_4_1_10_1025

private theorem a_4_1_10_2049 : aBlock 4 1 10 2049 = true := a_join (k := 9) (x := 2049) a_4_1_9_2049 a_4_1_9_2561

private theorem a_4_1_10_3073 : aBlock 4 1 10 3073 = true := a_join (k := 9) (x := 3073) a_4_1_9_3073 a_4_1_9_3585

private theorem a_4_1_11_2049 : aBlock 4 1 11 2049 = true := a_join (k := 10) (x := 2049) a_4_1_10_2049 a_4_1_10_3073

private theorem a_4_1_12_1 : aBlock 4 1 12 1 = true := a_join (k := 11) (x := 1) a_4_1_11_1 a_4_1_11_2049

private theorem a_4_1_13_1 : aBlock 4 1 13 1 = true := a_join (k := 12) (x := 1) a_4_1_12_1 a_4_1_12_4097

private theorem a_4_1_14_1 : aBlock 4 1 14 1 = true := a_join (k := 13) (x := 1) a_4_1_13_1 a_4_1_13_8193

private theorem a_4_1_15_1 : aBlock 4 1 15 1 = true := a_join (k := 14) (x := 1) a_4_1_14_1 a_4_1_14_16385

private theorem a_4_1_16_1 : aBlock 4 1 16 1 = true := a_join (k := 15) (x := 1) a_4_1_15_1 a_4_1_15_32769

private theorem b_4_0_0_1 : bBlock color 4 0 1 = true := b_leaf a_4_1_16_1

private theorem a_4_2_10_1 : aBlock 4 2 10 1 = true := a_join (k := 9) (x := 1) a_4_2_9_1 a_4_2_9_513

private theorem a_4_2_10_1025 : aBlock 4 2 10 1025 = true := a_join (k := 9) (x := 1025) a_4_2_9_1025 a_4_2_9_1537

private theorem a_4_2_11_1 : aBlock 4 2 11 1 = true := a_join (k := 10) (x := 1) a_4_2_10_1 a_4_2_10_1025

private theorem a_4_2_12_1 : aBlock 4 2 12 1 = true := a_join (k := 11) (x := 1) a_4_2_11_1 a_4_2_11_2049

private theorem a_4_2_13_1 : aBlock 4 2 13 1 = true := a_join (k := 12) (x := 1) a_4_2_12_1 a_4_2_12_4097

private theorem a_4_2_14_1 : aBlock 4 2 14 1 = true := a_join (k := 13) (x := 1) a_4_2_13_1 a_4_2_13_8193

private theorem a_4_2_15_1 : aBlock 4 2 15 1 = true := a_join (k := 14) (x := 1) a_4_2_14_1 a_4_2_14_16385

private theorem a_4_2_16_1 : aBlock 4 2 16 1 = true := a_join (k := 15) (x := 1) a_4_2_15_1 a_4_2_15_32769

private theorem b_4_0_0_2 : bBlock color 4 0 2 = true := b_leaf a_4_2_16_1

private theorem b_4_0_1_1 : bBlock color 4 1 1 = true := b_join (k := 0) (x := 1) b_4_0_0_1 b_4_0_0_2

private theorem a_4_3_10_1 : aBlock 4 3 10 1 = true := a_join (k := 9) (x := 1) a_4_3_9_1 a_4_3_9_513

private theorem a_4_3_11_1 : aBlock 4 3 11 1 = true := a_join (k := 10) (x := 1) a_4_3_10_1 a_4_3_10_1025

private theorem a_4_3_12_1 : aBlock 4 3 12 1 = true := a_join (k := 11) (x := 1) a_4_3_11_1 a_4_3_11_2049

private theorem a_4_3_13_1 : aBlock 4 3 13 1 = true := a_join (k := 12) (x := 1) a_4_3_12_1 a_4_3_12_4097

private theorem a_4_3_14_1 : aBlock 4 3 14 1 = true := a_join (k := 13) (x := 1) a_4_3_13_1 a_4_3_13_8193

private theorem a_4_3_15_1 : aBlock 4 3 15 1 = true := a_join (k := 14) (x := 1) a_4_3_14_1 a_4_3_14_16385

private theorem a_4_3_16_1 : aBlock 4 3 16 1 = true := a_join (k := 15) (x := 1) a_4_3_15_1 a_4_3_15_32769

private theorem b_4_0_0_3 : bBlock color 4 0 3 = true := b_leaf a_4_3_16_1

private theorem a_4_4_10_1 : aBlock 4 4 10 1 = true := a_join (k := 9) (x := 1) a_4_4_9_1 a_4_4_9_513

private theorem a_4_4_11_1 : aBlock 4 4 11 1 = true := a_join (k := 10) (x := 1) a_4_4_10_1 a_4_4_10_1025

private theorem a_4_4_12_1 : aBlock 4 4 12 1 = true := a_join (k := 11) (x := 1) a_4_4_11_1 a_4_4_11_2049

private theorem a_4_4_13_1 : aBlock 4 4 13 1 = true := a_join (k := 12) (x := 1) a_4_4_12_1 a_4_4_12_4097

private theorem a_4_4_14_1 : aBlock 4 4 14 1 = true := a_join (k := 13) (x := 1) a_4_4_13_1 a_4_4_13_8193

private theorem a_4_4_15_1 : aBlock 4 4 15 1 = true := a_join (k := 14) (x := 1) a_4_4_14_1 a_4_4_14_16385

private theorem a_4_4_16_1 : aBlock 4 4 16 1 = true := a_join (k := 15) (x := 1) a_4_4_15_1 a_4_4_15_32769

private theorem b_4_0_0_4 : bBlock color 4 0 4 = true := b_leaf a_4_4_16_1

private theorem b_4_0_1_3 : bBlock color 4 1 3 = true := b_join (k := 0) (x := 3) b_4_0_0_3 b_4_0_0_4

private theorem b_4_0_2_1 : bBlock color 4 2 1 = true := b_join (k := 1) (x := 1) b_4_0_1_1 b_4_0_1_3

private theorem b_4_0_1_5 : bBlock color 4 1 5 = true := b_join (k := 0) (x := 5) b_4_0_0_5 b_4_0_0_6

private theorem b_4_0_2_5 : bBlock color 4 2 5 = true := b_join (k := 1) (x := 5) b_4_0_1_5 b_4_0_1_7

private theorem b_4_0_3_1 : bBlock color 4 3 1 = true := b_join (k := 2) (x := 1) b_4_0_2_1 b_4_0_2_5

private theorem b_4_0_2_9 : bBlock color 4 2 9 = true := b_join (k := 1) (x := 9) b_4_0_1_9 b_4_0_1_11

private theorem b_4_0_3_9 : bBlock color 4 3 9 = true := b_join (k := 2) (x := 9) b_4_0_2_9 b_4_0_2_13

private theorem b_4_0_4_1 : bBlock color 4 4 1 = true := b_join (k := 3) (x := 1) b_4_0_3_1 b_4_0_3_9

private theorem b_4_0_3_17 : bBlock color 4 3 17 = true := b_join (k := 2) (x := 17) b_4_0_2_17 b_4_0_2_21

private theorem b_4_0_4_17 : bBlock color 4 4 17 = true := b_join (k := 3) (x := 17) b_4_0_3_17 b_4_0_3_25

private theorem b_4_0_5_1 : bBlock color 4 5 1 = true := b_join (k := 4) (x := 1) b_4_0_4_1 b_4_0_4_17

private theorem b_4_0_5_33 : bBlock color 4 5 33 = true := b_join (k := 4) (x := 33) b_4_0_4_33 b_4_0_4_49

private theorem b_4_0_6_1 : bBlock color 4 6 1 = true := b_join (k := 5) (x := 1) b_4_0_5_1 b_4_0_5_33

private theorem b_4_0_6_65 : bBlock color 4 6 65 = true := b_join (k := 5) (x := 65) b_4_0_5_65 b_4_0_5_97

private theorem b_4_0_7_1 : bBlock color 4 7 1 = true := b_join (k := 6) (x := 1) b_4_0_6_1 b_4_0_6_65

private theorem b_4_0_8_1 : bBlock color 4 8 1 = true := b_join (k := 7) (x := 1) b_4_0_7_1 b_4_0_7_129

private theorem b_4_0_9_1 : bBlock color 4 9 1 = true := b_join (k := 8) (x := 1) b_4_0_8_1 b_4_0_8_257

private theorem b_4_0_10_1 : bBlock color 4 10 1 = true := b_join (k := 9) (x := 1) b_4_0_9_1 b_4_0_9_513

private theorem b_4_0_11_1 : bBlock color 4 11 1 = true := b_join (k := 10) (x := 1) b_4_0_10_1 b_4_0_10_1025

private theorem b_4_0_12_1 : bBlock color 4 12 1 = true := b_join (k := 11) (x := 1) b_4_0_11_1 b_4_0_11_2049

private theorem c_0_0_0_4 : rowBlock 0 4 = true := row_leaf (c := 4) b_4_0_12_1

private theorem c_0_0_1_3 : rowBlock 1 3 = true := rows_combine (k := 0) (x := 3) c_0_0_0_3 c_0_0_0_4

private theorem c_0_0_2_1 : rowBlock 2 1 = true := rows_combine (k := 1) (x := 1) c_0_0_1_1 c_0_0_1_3

private theorem a_5_1_10_1 : aBlock 5 1 10 1 = true := a_join (k := 9) (x := 1) a_5_1_9_1 a_5_1_9_513

private theorem a_5_1_10_1025 : aBlock 5 1 10 1025 = true := a_join (k := 9) (x := 1025) a_5_1_9_1025 a_5_1_9_1537

private theorem a_5_1_11_1 : aBlock 5 1 11 1 = true := a_join (k := 10) (x := 1) a_5_1_10_1 a_5_1_10_1025

private theorem a_5_1_10_2049 : aBlock 5 1 10 2049 = true := a_join (k := 9) (x := 2049) a_5_1_9_2049 a_5_1_9_2561

private theorem a_5_1_11_2049 : aBlock 5 1 11 2049 = true := a_join (k := 10) (x := 2049) a_5_1_10_2049 a_5_1_10_3073

private theorem a_5_1_12_1 : aBlock 5 1 12 1 = true := a_join (k := 11) (x := 1) a_5_1_11_1 a_5_1_11_2049

private theorem a_5_1_13_1 : aBlock 5 1 13 1 = true := a_join (k := 12) (x := 1) a_5_1_12_1 a_5_1_12_4097

private theorem a_5_1_14_1 : aBlock 5 1 14 1 = true := a_join (k := 13) (x := 1) a_5_1_13_1 a_5_1_13_8193

private theorem a_5_1_15_1 : aBlock 5 1 15 1 = true := a_join (k := 14) (x := 1) a_5_1_14_1 a_5_1_14_16385

private theorem a_5_1_16_1 : aBlock 5 1 16 1 = true := a_join (k := 15) (x := 1) a_5_1_15_1 a_5_1_15_32769

private theorem b_5_0_0_1 : bBlock color 5 0 1 = true := b_leaf a_5_1_16_1

private theorem a_5_2_10_1 : aBlock 5 2 10 1 = true := a_join (k := 9) (x := 1) a_5_2_9_1 a_5_2_9_513

private theorem a_5_2_11_1 : aBlock 5 2 11 1 = true := a_join (k := 10) (x := 1) a_5_2_10_1 a_5_2_10_1025

private theorem a_5_2_12_1 : aBlock 5 2 12 1 = true := a_join (k := 11) (x := 1) a_5_2_11_1 a_5_2_11_2049

private theorem a_5_2_13_1 : aBlock 5 2 13 1 = true := a_join (k := 12) (x := 1) a_5_2_12_1 a_5_2_12_4097

private theorem a_5_2_14_1 : aBlock 5 2 14 1 = true := a_join (k := 13) (x := 1) a_5_2_13_1 a_5_2_13_8193

private theorem a_5_2_15_1 : aBlock 5 2 15 1 = true := a_join (k := 14) (x := 1) a_5_2_14_1 a_5_2_14_16385

private theorem a_5_2_16_1 : aBlock 5 2 16 1 = true := a_join (k := 15) (x := 1) a_5_2_15_1 a_5_2_15_32769

private theorem b_5_0_0_2 : bBlock color 5 0 2 = true := b_leaf a_5_2_16_1

private theorem b_5_0_1_1 : bBlock color 5 1 1 = true := b_join (k := 0) (x := 1) b_5_0_0_1 b_5_0_0_2

private theorem a_5_3_10_1 : aBlock 5 3 10 1 = true := a_join (k := 9) (x := 1) a_5_3_9_1 a_5_3_9_513

private theorem a_5_3_11_1 : aBlock 5 3 11 1 = true := a_join (k := 10) (x := 1) a_5_3_10_1 a_5_3_10_1025

private theorem a_5_3_12_1 : aBlock 5 3 12 1 = true := a_join (k := 11) (x := 1) a_5_3_11_1 a_5_3_11_2049

private theorem a_5_3_13_1 : aBlock 5 3 13 1 = true := a_join (k := 12) (x := 1) a_5_3_12_1 a_5_3_12_4097

private theorem a_5_3_14_1 : aBlock 5 3 14 1 = true := a_join (k := 13) (x := 1) a_5_3_13_1 a_5_3_13_8193

private theorem a_5_3_15_1 : aBlock 5 3 15 1 = true := a_join (k := 14) (x := 1) a_5_3_14_1 a_5_3_14_16385

private theorem a_5_3_16_1 : aBlock 5 3 16 1 = true := a_join (k := 15) (x := 1) a_5_3_15_1 a_5_3_15_32769

private theorem b_5_0_0_3 : bBlock color 5 0 3 = true := b_leaf a_5_3_16_1

private theorem b_5_0_1_3 : bBlock color 5 1 3 = true := b_join (k := 0) (x := 3) b_5_0_0_3 b_5_0_0_4

private theorem b_5_0_2_1 : bBlock color 5 2 1 = true := b_join (k := 1) (x := 1) b_5_0_1_1 b_5_0_1_3

private theorem b_5_0_1_5 : bBlock color 5 1 5 = true := b_join (k := 0) (x := 5) b_5_0_0_5 b_5_0_0_6

private theorem b_5_0_2_5 : bBlock color 5 2 5 = true := b_join (k := 1) (x := 5) b_5_0_1_5 b_5_0_1_7

private theorem b_5_0_3_1 : bBlock color 5 3 1 = true := b_join (k := 2) (x := 1) b_5_0_2_1 b_5_0_2_5

private theorem b_5_0_3_9 : bBlock color 5 3 9 = true := b_join (k := 2) (x := 9) b_5_0_2_9 b_5_0_2_13

private theorem b_5_0_4_1 : bBlock color 5 4 1 = true := b_join (k := 3) (x := 1) b_5_0_3_1 b_5_0_3_9

private theorem b_5_0_4_17 : bBlock color 5 4 17 = true := b_join (k := 3) (x := 17) b_5_0_3_17 b_5_0_3_25

private theorem b_5_0_5_1 : bBlock color 5 5 1 = true := b_join (k := 4) (x := 1) b_5_0_4_1 b_5_0_4_17

private theorem b_5_0_6_1 : bBlock color 5 6 1 = true := b_join (k := 5) (x := 1) b_5_0_5_1 b_5_0_5_33

private theorem b_5_0_7_1 : bBlock color 5 7 1 = true := b_join (k := 6) (x := 1) b_5_0_6_1 b_5_0_6_65

private theorem b_5_0_8_1 : bBlock color 5 8 1 = true := b_join (k := 7) (x := 1) b_5_0_7_1 b_5_0_7_129

private theorem b_5_0_9_1 : bBlock color 5 9 1 = true := b_join (k := 8) (x := 1) b_5_0_8_1 b_5_0_8_257

private theorem b_5_0_10_1 : bBlock color 5 10 1 = true := b_join (k := 9) (x := 1) b_5_0_9_1 b_5_0_9_513

private theorem b_5_0_11_1 : bBlock color 5 11 1 = true := b_join (k := 10) (x := 1) b_5_0_10_1 b_5_0_10_1025

private theorem b_5_0_12_1 : bBlock color 5 12 1 = true := b_join (k := 11) (x := 1) b_5_0_11_1 b_5_0_11_2049

private theorem c_0_0_0_5 : rowBlock 0 5 = true := row_leaf (c := 5) b_5_0_12_1

private theorem a_6_1_10_1 : aBlock 6 1 10 1 = true := a_join (k := 9) (x := 1) a_6_1_9_1 a_6_1_9_513

private theorem a_6_1_10_1025 : aBlock 6 1 10 1025 = true := a_join (k := 9) (x := 1025) a_6_1_9_1025 a_6_1_9_1537

private theorem a_6_1_11_1 : aBlock 6 1 11 1 = true := a_join (k := 10) (x := 1) a_6_1_10_1 a_6_1_10_1025

private theorem a_6_1_12_1 : aBlock 6 1 12 1 = true := a_join (k := 11) (x := 1) a_6_1_11_1 a_6_1_11_2049

private theorem a_6_1_13_1 : aBlock 6 1 13 1 = true := a_join (k := 12) (x := 1) a_6_1_12_1 a_6_1_12_4097

private theorem a_6_1_14_1 : aBlock 6 1 14 1 = true := a_join (k := 13) (x := 1) a_6_1_13_1 a_6_1_13_8193

private theorem a_6_1_15_1 : aBlock 6 1 15 1 = true := a_join (k := 14) (x := 1) a_6_1_14_1 a_6_1_14_16385

private theorem a_6_1_16_1 : aBlock 6 1 16 1 = true := a_join (k := 15) (x := 1) a_6_1_15_1 a_6_1_15_32769

private theorem b_6_0_0_1 : bBlock color 6 0 1 = true := b_leaf a_6_1_16_1

private theorem a_6_2_10_1 : aBlock 6 2 10 1 = true := a_join (k := 9) (x := 1) a_6_2_9_1 a_6_2_9_513

private theorem a_6_2_11_1 : aBlock 6 2 11 1 = true := a_join (k := 10) (x := 1) a_6_2_10_1 a_6_2_10_1025

private theorem a_6_2_12_1 : aBlock 6 2 12 1 = true := a_join (k := 11) (x := 1) a_6_2_11_1 a_6_2_11_2049

private theorem a_6_2_13_1 : aBlock 6 2 13 1 = true := a_join (k := 12) (x := 1) a_6_2_12_1 a_6_2_12_4097

private theorem a_6_2_14_1 : aBlock 6 2 14 1 = true := a_join (k := 13) (x := 1) a_6_2_13_1 a_6_2_13_8193

private theorem a_6_2_15_1 : aBlock 6 2 15 1 = true := a_join (k := 14) (x := 1) a_6_2_14_1 a_6_2_14_16385

private theorem a_6_2_16_1 : aBlock 6 2 16 1 = true := a_join (k := 15) (x := 1) a_6_2_15_1 a_6_2_15_32769

private theorem b_6_0_0_2 : bBlock color 6 0 2 = true := b_leaf a_6_2_16_1

private theorem b_6_0_1_1 : bBlock color 6 1 1 = true := b_join (k := 0) (x := 1) b_6_0_0_1 b_6_0_0_2

private theorem b_6_0_1_3 : bBlock color 6 1 3 = true := b_join (k := 0) (x := 3) b_6_0_0_3 b_6_0_0_4

private theorem b_6_0_2_1 : bBlock color 6 2 1 = true := b_join (k := 1) (x := 1) b_6_0_1_1 b_6_0_1_3

private theorem b_6_0_2_5 : bBlock color 6 2 5 = true := b_join (k := 1) (x := 5) b_6_0_1_5 b_6_0_1_7

private theorem b_6_0_3_1 : bBlock color 6 3 1 = true := b_join (k := 2) (x := 1) b_6_0_2_1 b_6_0_2_5

private theorem b_6_0_3_9 : bBlock color 6 3 9 = true := b_join (k := 2) (x := 9) b_6_0_2_9 b_6_0_2_13

private theorem b_6_0_4_1 : bBlock color 6 4 1 = true := b_join (k := 3) (x := 1) b_6_0_3_1 b_6_0_3_9

private theorem b_6_0_5_1 : bBlock color 6 5 1 = true := b_join (k := 4) (x := 1) b_6_0_4_1 b_6_0_4_17

private theorem b_6_0_6_1 : bBlock color 6 6 1 = true := b_join (k := 5) (x := 1) b_6_0_5_1 b_6_0_5_33

private theorem b_6_0_7_1 : bBlock color 6 7 1 = true := b_join (k := 6) (x := 1) b_6_0_6_1 b_6_0_6_65

private theorem b_6_0_8_1 : bBlock color 6 8 1 = true := b_join (k := 7) (x := 1) b_6_0_7_1 b_6_0_7_129

private theorem b_6_0_9_1 : bBlock color 6 9 1 = true := b_join (k := 8) (x := 1) b_6_0_8_1 b_6_0_8_257

private theorem b_6_0_10_1 : bBlock color 6 10 1 = true := b_join (k := 9) (x := 1) b_6_0_9_1 b_6_0_9_513

private theorem b_6_0_11_1 : bBlock color 6 11 1 = true := b_join (k := 10) (x := 1) b_6_0_10_1 b_6_0_10_1025

private theorem b_6_0_12_1 : bBlock color 6 12 1 = true := b_join (k := 11) (x := 1) b_6_0_11_1 b_6_0_11_2049

private theorem c_0_0_0_6 : rowBlock 0 6 = true := row_leaf (c := 6) b_6_0_12_1

private theorem c_0_0_1_5 : rowBlock 1 5 = true := rows_combine (k := 0) (x := 5) c_0_0_0_5 c_0_0_0_6

private theorem a_7_1_10_1 : aBlock 7 1 10 1 = true := a_join (k := 9) (x := 1) a_7_1_9_1 a_7_1_9_513

private theorem a_7_1_10_1025 : aBlock 7 1 10 1025 = true := a_join (k := 9) (x := 1025) a_7_1_9_1025 a_7_1_9_1537

private theorem a_7_1_11_1 : aBlock 7 1 11 1 = true := a_join (k := 10) (x := 1) a_7_1_10_1 a_7_1_10_1025

private theorem a_7_1_12_1 : aBlock 7 1 12 1 = true := a_join (k := 11) (x := 1) a_7_1_11_1 a_7_1_11_2049

private theorem a_7_1_13_1 : aBlock 7 1 13 1 = true := a_join (k := 12) (x := 1) a_7_1_12_1 a_7_1_12_4097

private theorem a_7_1_14_1 : aBlock 7 1 14 1 = true := a_join (k := 13) (x := 1) a_7_1_13_1 a_7_1_13_8193

private theorem a_7_1_15_1 : aBlock 7 1 15 1 = true := a_join (k := 14) (x := 1) a_7_1_14_1 a_7_1_14_16385

private theorem a_7_1_16_1 : aBlock 7 1 16 1 = true := a_join (k := 15) (x := 1) a_7_1_15_1 a_7_1_15_32769

private theorem b_7_0_0_1 : bBlock color 7 0 1 = true := b_leaf a_7_1_16_1

private theorem a_7_2_10_1 : aBlock 7 2 10 1 = true := a_join (k := 9) (x := 1) a_7_2_9_1 a_7_2_9_513

private theorem a_7_2_11_1 : aBlock 7 2 11 1 = true := a_join (k := 10) (x := 1) a_7_2_10_1 a_7_2_10_1025

private theorem a_7_2_12_1 : aBlock 7 2 12 1 = true := a_join (k := 11) (x := 1) a_7_2_11_1 a_7_2_11_2049

private theorem a_7_2_13_1 : aBlock 7 2 13 1 = true := a_join (k := 12) (x := 1) a_7_2_12_1 a_7_2_12_4097

private theorem a_7_2_14_1 : aBlock 7 2 14 1 = true := a_join (k := 13) (x := 1) a_7_2_13_1 a_7_2_13_8193

private theorem a_7_2_15_1 : aBlock 7 2 15 1 = true := a_join (k := 14) (x := 1) a_7_2_14_1 a_7_2_14_16385

private theorem a_7_2_16_1 : aBlock 7 2 16 1 = true := a_join (k := 15) (x := 1) a_7_2_15_1 a_7_2_15_32769

private theorem b_7_0_0_2 : bBlock color 7 0 2 = true := b_leaf a_7_2_16_1

private theorem b_7_0_1_1 : bBlock color 7 1 1 = true := b_join (k := 0) (x := 1) b_7_0_0_1 b_7_0_0_2

private theorem b_7_0_1_3 : bBlock color 7 1 3 = true := b_join (k := 0) (x := 3) b_7_0_0_3 b_7_0_0_4

private theorem b_7_0_2_1 : bBlock color 7 2 1 = true := b_join (k := 1) (x := 1) b_7_0_1_1 b_7_0_1_3

private theorem b_7_0_3_1 : bBlock color 7 3 1 = true := b_join (k := 2) (x := 1) b_7_0_2_1 b_7_0_2_5

private theorem b_7_0_4_1 : bBlock color 7 4 1 = true := b_join (k := 3) (x := 1) b_7_0_3_1 b_7_0_3_9

private theorem b_7_0_5_1 : bBlock color 7 5 1 = true := b_join (k := 4) (x := 1) b_7_0_4_1 b_7_0_4_17

private theorem b_7_0_6_1 : bBlock color 7 6 1 = true := b_join (k := 5) (x := 1) b_7_0_5_1 b_7_0_5_33

private theorem b_7_0_7_1 : bBlock color 7 7 1 = true := b_join (k := 6) (x := 1) b_7_0_6_1 b_7_0_6_65

private theorem b_7_0_8_1 : bBlock color 7 8 1 = true := b_join (k := 7) (x := 1) b_7_0_7_1 b_7_0_7_129

private theorem b_7_0_9_1 : bBlock color 7 9 1 = true := b_join (k := 8) (x := 1) b_7_0_8_1 b_7_0_8_257

private theorem b_7_0_10_1 : bBlock color 7 10 1 = true := b_join (k := 9) (x := 1) b_7_0_9_1 b_7_0_9_513

private theorem b_7_0_11_1 : bBlock color 7 11 1 = true := b_join (k := 10) (x := 1) b_7_0_10_1 b_7_0_10_1025

private theorem b_7_0_12_1 : bBlock color 7 12 1 = true := b_join (k := 11) (x := 1) b_7_0_11_1 b_7_0_11_2049

private theorem c_0_0_0_7 : rowBlock 0 7 = true := row_leaf (c := 7) b_7_0_12_1

private theorem a_8_1_10_1 : aBlock 8 1 10 1 = true := a_join (k := 9) (x := 1) a_8_1_9_1 a_8_1_9_513

private theorem a_8_1_11_1 : aBlock 8 1 11 1 = true := a_join (k := 10) (x := 1) a_8_1_10_1 a_8_1_10_1025

private theorem a_8_1_12_1 : aBlock 8 1 12 1 = true := a_join (k := 11) (x := 1) a_8_1_11_1 a_8_1_11_2049

private theorem a_8_1_13_1 : aBlock 8 1 13 1 = true := a_join (k := 12) (x := 1) a_8_1_12_1 a_8_1_12_4097

private theorem a_8_1_14_1 : aBlock 8 1 14 1 = true := a_join (k := 13) (x := 1) a_8_1_13_1 a_8_1_13_8193

private theorem a_8_1_15_1 : aBlock 8 1 15 1 = true := a_join (k := 14) (x := 1) a_8_1_14_1 a_8_1_14_16385

private theorem a_8_1_16_1 : aBlock 8 1 16 1 = true := a_join (k := 15) (x := 1) a_8_1_15_1 a_8_1_15_32769

private theorem b_8_0_0_1 : bBlock color 8 0 1 = true := b_leaf a_8_1_16_1

private theorem b_8_0_1_1 : bBlock color 8 1 1 = true := b_join (k := 0) (x := 1) b_8_0_0_1 b_8_0_0_2

private theorem b_8_0_2_1 : bBlock color 8 2 1 = true := b_join (k := 1) (x := 1) b_8_0_1_1 b_8_0_1_3

private theorem b_8_0_3_1 : bBlock color 8 3 1 = true := b_join (k := 2) (x := 1) b_8_0_2_1 b_8_0_2_5

private theorem b_8_0_4_1 : bBlock color 8 4 1 = true := b_join (k := 3) (x := 1) b_8_0_3_1 b_8_0_3_9

private theorem b_8_0_5_1 : bBlock color 8 5 1 = true := b_join (k := 4) (x := 1) b_8_0_4_1 b_8_0_4_17

private theorem b_8_0_6_1 : bBlock color 8 6 1 = true := b_join (k := 5) (x := 1) b_8_0_5_1 b_8_0_5_33

private theorem b_8_0_7_1 : bBlock color 8 7 1 = true := b_join (k := 6) (x := 1) b_8_0_6_1 b_8_0_6_65

private theorem b_8_0_8_1 : bBlock color 8 8 1 = true := b_join (k := 7) (x := 1) b_8_0_7_1 b_8_0_7_129

private theorem b_8_0_9_1 : bBlock color 8 9 1 = true := b_join (k := 8) (x := 1) b_8_0_8_1 b_8_0_8_257

private theorem b_8_0_10_1 : bBlock color 8 10 1 = true := b_join (k := 9) (x := 1) b_8_0_9_1 b_8_0_9_513

private theorem b_8_0_11_1 : bBlock color 8 11 1 = true := b_join (k := 10) (x := 1) b_8_0_10_1 b_8_0_10_1025

private theorem b_8_0_12_1 : bBlock color 8 12 1 = true := b_join (k := 11) (x := 1) b_8_0_11_1 b_8_0_11_2049

private theorem c_0_0_0_8 : rowBlock 0 8 = true := row_leaf (c := 8) b_8_0_12_1

private theorem c_0_0_1_7 : rowBlock 1 7 = true := rows_combine (k := 0) (x := 7) c_0_0_0_7 c_0_0_0_8

private theorem c_0_0_2_5 : rowBlock 2 5 = true := rows_combine (k := 1) (x := 5) c_0_0_1_5 c_0_0_1_7

private theorem c_0_0_3_1 : rowBlock 3 1 = true := rows_combine (k := 2) (x := 1) c_0_0_2_1 c_0_0_2_5

private theorem a_9_1_10_1 : aBlock 9 1 10 1 = true := a_join (k := 9) (x := 1) a_9_1_9_1 a_9_1_9_513

private theorem a_9_1_11_1 : aBlock 9 1 11 1 = true := a_join (k := 10) (x := 1) a_9_1_10_1 a_9_1_10_1025

private theorem a_9_1_12_1 : aBlock 9 1 12 1 = true := a_join (k := 11) (x := 1) a_9_1_11_1 a_9_1_11_2049

private theorem a_9_1_13_1 : aBlock 9 1 13 1 = true := a_join (k := 12) (x := 1) a_9_1_12_1 a_9_1_12_4097

private theorem a_9_1_14_1 : aBlock 9 1 14 1 = true := a_join (k := 13) (x := 1) a_9_1_13_1 a_9_1_13_8193

private theorem a_9_1_15_1 : aBlock 9 1 15 1 = true := a_join (k := 14) (x := 1) a_9_1_14_1 a_9_1_14_16385

private theorem a_9_1_16_1 : aBlock 9 1 16 1 = true := a_join (k := 15) (x := 1) a_9_1_15_1 a_9_1_15_32769

private theorem b_9_0_0_1 : bBlock color 9 0 1 = true := b_leaf a_9_1_16_1

private theorem b_9_0_1_1 : bBlock color 9 1 1 = true := b_join (k := 0) (x := 1) b_9_0_0_1 b_9_0_0_2

private theorem b_9_0_2_1 : bBlock color 9 2 1 = true := b_join (k := 1) (x := 1) b_9_0_1_1 b_9_0_1_3

private theorem b_9_0_3_1 : bBlock color 9 3 1 = true := b_join (k := 2) (x := 1) b_9_0_2_1 b_9_0_2_5

private theorem b_9_0_4_1 : bBlock color 9 4 1 = true := b_join (k := 3) (x := 1) b_9_0_3_1 b_9_0_3_9

private theorem b_9_0_5_1 : bBlock color 9 5 1 = true := b_join (k := 4) (x := 1) b_9_0_4_1 b_9_0_4_17

private theorem b_9_0_6_1 : bBlock color 9 6 1 = true := b_join (k := 5) (x := 1) b_9_0_5_1 b_9_0_5_33

private theorem b_9_0_7_1 : bBlock color 9 7 1 = true := b_join (k := 6) (x := 1) b_9_0_6_1 b_9_0_6_65

private theorem b_9_0_8_1 : bBlock color 9 8 1 = true := b_join (k := 7) (x := 1) b_9_0_7_1 b_9_0_7_129

private theorem b_9_0_9_1 : bBlock color 9 9 1 = true := b_join (k := 8) (x := 1) b_9_0_8_1 b_9_0_8_257

private theorem b_9_0_10_1 : bBlock color 9 10 1 = true := b_join (k := 9) (x := 1) b_9_0_9_1 b_9_0_9_513

private theorem b_9_0_11_1 : bBlock color 9 11 1 = true := b_join (k := 10) (x := 1) b_9_0_10_1 b_9_0_10_1025

private theorem b_9_0_12_1 : bBlock color 9 12 1 = true := b_join (k := 11) (x := 1) b_9_0_11_1 b_9_0_11_2049

private theorem c_0_0_0_9 : rowBlock 0 9 = true := row_leaf (c := 9) b_9_0_12_1

private theorem a_10_1_10_1 : aBlock 10 1 10 1 = true := a_join (k := 9) (x := 1) a_10_1_9_1 a_10_1_9_513

private theorem a_10_1_11_1 : aBlock 10 1 11 1 = true := a_join (k := 10) (x := 1) a_10_1_10_1 a_10_1_10_1025

private theorem a_10_1_12_1 : aBlock 10 1 12 1 = true := a_join (k := 11) (x := 1) a_10_1_11_1 a_10_1_11_2049

private theorem a_10_1_13_1 : aBlock 10 1 13 1 = true := a_join (k := 12) (x := 1) a_10_1_12_1 a_10_1_12_4097

private theorem a_10_1_14_1 : aBlock 10 1 14 1 = true := a_join (k := 13) (x := 1) a_10_1_13_1 a_10_1_13_8193

private theorem a_10_1_15_1 : aBlock 10 1 15 1 = true := a_join (k := 14) (x := 1) a_10_1_14_1 a_10_1_14_16385

private theorem a_10_1_16_1 : aBlock 10 1 16 1 = true := a_join (k := 15) (x := 1) a_10_1_15_1 a_10_1_15_32769

private theorem b_10_0_0_1 : bBlock color 10 0 1 = true := b_leaf a_10_1_16_1

private theorem b_10_0_1_1 : bBlock color 10 1 1 = true := b_join (k := 0) (x := 1) b_10_0_0_1 b_10_0_0_2

private theorem b_10_0_2_1 : bBlock color 10 2 1 = true := b_join (k := 1) (x := 1) b_10_0_1_1 b_10_0_1_3

private theorem b_10_0_3_1 : bBlock color 10 3 1 = true := b_join (k := 2) (x := 1) b_10_0_2_1 b_10_0_2_5

private theorem b_10_0_4_1 : bBlock color 10 4 1 = true := b_join (k := 3) (x := 1) b_10_0_3_1 b_10_0_3_9

private theorem b_10_0_5_1 : bBlock color 10 5 1 = true := b_join (k := 4) (x := 1) b_10_0_4_1 b_10_0_4_17

private theorem b_10_0_6_1 : bBlock color 10 6 1 = true := b_join (k := 5) (x := 1) b_10_0_5_1 b_10_0_5_33

private theorem b_10_0_7_1 : bBlock color 10 7 1 = true := b_join (k := 6) (x := 1) b_10_0_6_1 b_10_0_6_65

private theorem b_10_0_8_1 : bBlock color 10 8 1 = true := b_join (k := 7) (x := 1) b_10_0_7_1 b_10_0_7_129

private theorem b_10_0_9_1 : bBlock color 10 9 1 = true := b_join (k := 8) (x := 1) b_10_0_8_1 b_10_0_8_257

private theorem b_10_0_10_1 : bBlock color 10 10 1 = true := b_join (k := 9) (x := 1) b_10_0_9_1 b_10_0_9_513

private theorem b_10_0_11_1 : bBlock color 10 11 1 = true := b_join (k := 10) (x := 1) b_10_0_10_1 b_10_0_10_1025

private theorem b_10_0_12_1 : bBlock color 10 12 1 = true := b_join (k := 11) (x := 1) b_10_0_11_1 b_10_0_11_2049

private theorem c_0_0_0_10 : rowBlock 0 10 = true := row_leaf (c := 10) b_10_0_12_1

private theorem c_0_0_1_9 : rowBlock 1 9 = true := rows_combine (k := 0) (x := 9) c_0_0_0_9 c_0_0_0_10

private theorem a_11_1_10_1 : aBlock 11 1 10 1 = true := a_join (k := 9) (x := 1) a_11_1_9_1 a_11_1_9_513

private theorem a_11_1_11_1 : aBlock 11 1 11 1 = true := a_join (k := 10) (x := 1) a_11_1_10_1 a_11_1_10_1025

private theorem a_11_1_12_1 : aBlock 11 1 12 1 = true := a_join (k := 11) (x := 1) a_11_1_11_1 a_11_1_11_2049

private theorem a_11_1_13_1 : aBlock 11 1 13 1 = true := a_join (k := 12) (x := 1) a_11_1_12_1 a_11_1_12_4097

private theorem a_11_1_14_1 : aBlock 11 1 14 1 = true := a_join (k := 13) (x := 1) a_11_1_13_1 a_11_1_13_8193

private theorem a_11_1_15_1 : aBlock 11 1 15 1 = true := a_join (k := 14) (x := 1) a_11_1_14_1 a_11_1_14_16385

private theorem a_11_1_16_1 : aBlock 11 1 16 1 = true := a_join (k := 15) (x := 1) a_11_1_15_1 a_11_1_15_32769

private theorem b_11_0_0_1 : bBlock color 11 0 1 = true := b_leaf a_11_1_16_1

private theorem b_11_0_1_1 : bBlock color 11 1 1 = true := b_join (k := 0) (x := 1) b_11_0_0_1 b_11_0_0_2

private theorem b_11_0_2_1 : bBlock color 11 2 1 = true := b_join (k := 1) (x := 1) b_11_0_1_1 b_11_0_1_3

private theorem b_11_0_3_1 : bBlock color 11 3 1 = true := b_join (k := 2) (x := 1) b_11_0_2_1 b_11_0_2_5

private theorem b_11_0_4_1 : bBlock color 11 4 1 = true := b_join (k := 3) (x := 1) b_11_0_3_1 b_11_0_3_9

private theorem b_11_0_5_1 : bBlock color 11 5 1 = true := b_join (k := 4) (x := 1) b_11_0_4_1 b_11_0_4_17

private theorem b_11_0_6_1 : bBlock color 11 6 1 = true := b_join (k := 5) (x := 1) b_11_0_5_1 b_11_0_5_33

private theorem b_11_0_7_1 : bBlock color 11 7 1 = true := b_join (k := 6) (x := 1) b_11_0_6_1 b_11_0_6_65

private theorem b_11_0_8_1 : bBlock color 11 8 1 = true := b_join (k := 7) (x := 1) b_11_0_7_1 b_11_0_7_129

private theorem b_11_0_9_1 : bBlock color 11 9 1 = true := b_join (k := 8) (x := 1) b_11_0_8_1 b_11_0_8_257

private theorem b_11_0_10_1 : bBlock color 11 10 1 = true := b_join (k := 9) (x := 1) b_11_0_9_1 b_11_0_9_513

private theorem b_11_0_11_1 : bBlock color 11 11 1 = true := b_join (k := 10) (x := 1) b_11_0_10_1 b_11_0_10_1025

private theorem b_11_0_12_1 : bBlock color 11 12 1 = true := b_join (k := 11) (x := 1) b_11_0_11_1 b_11_0_11_2049

private theorem c_0_0_0_11 : rowBlock 0 11 = true := row_leaf (c := 11) b_11_0_12_1

private theorem a_12_1_10_1 : aBlock 12 1 10 1 = true := a_join (k := 9) (x := 1) a_12_1_9_1 a_12_1_9_513

private theorem a_12_1_11_1 : aBlock 12 1 11 1 = true := a_join (k := 10) (x := 1) a_12_1_10_1 a_12_1_10_1025

private theorem a_12_1_12_1 : aBlock 12 1 12 1 = true := a_join (k := 11) (x := 1) a_12_1_11_1 a_12_1_11_2049

private theorem a_12_1_13_1 : aBlock 12 1 13 1 = true := a_join (k := 12) (x := 1) a_12_1_12_1 a_12_1_12_4097

private theorem a_12_1_14_1 : aBlock 12 1 14 1 = true := a_join (k := 13) (x := 1) a_12_1_13_1 a_12_1_13_8193

private theorem a_12_1_15_1 : aBlock 12 1 15 1 = true := a_join (k := 14) (x := 1) a_12_1_14_1 a_12_1_14_16385

private theorem a_12_1_16_1 : aBlock 12 1 16 1 = true := a_join (k := 15) (x := 1) a_12_1_15_1 a_12_1_15_32769

private theorem b_12_0_0_1 : bBlock color 12 0 1 = true := b_leaf a_12_1_16_1

private theorem b_12_0_1_1 : bBlock color 12 1 1 = true := b_join (k := 0) (x := 1) b_12_0_0_1 b_12_0_0_2

private theorem b_12_0_2_1 : bBlock color 12 2 1 = true := b_join (k := 1) (x := 1) b_12_0_1_1 b_12_0_1_3

private theorem b_12_0_3_1 : bBlock color 12 3 1 = true := b_join (k := 2) (x := 1) b_12_0_2_1 b_12_0_2_5

private theorem b_12_0_4_1 : bBlock color 12 4 1 = true := b_join (k := 3) (x := 1) b_12_0_3_1 b_12_0_3_9

private theorem b_12_0_5_1 : bBlock color 12 5 1 = true := b_join (k := 4) (x := 1) b_12_0_4_1 b_12_0_4_17

private theorem b_12_0_6_1 : bBlock color 12 6 1 = true := b_join (k := 5) (x := 1) b_12_0_5_1 b_12_0_5_33

private theorem b_12_0_7_1 : bBlock color 12 7 1 = true := b_join (k := 6) (x := 1) b_12_0_6_1 b_12_0_6_65

private theorem b_12_0_8_1 : bBlock color 12 8 1 = true := b_join (k := 7) (x := 1) b_12_0_7_1 b_12_0_7_129

private theorem b_12_0_9_1 : bBlock color 12 9 1 = true := b_join (k := 8) (x := 1) b_12_0_8_1 b_12_0_8_257

private theorem b_12_0_10_1 : bBlock color 12 10 1 = true := b_join (k := 9) (x := 1) b_12_0_9_1 b_12_0_9_513

private theorem b_12_0_11_1 : bBlock color 12 11 1 = true := b_join (k := 10) (x := 1) b_12_0_10_1 b_12_0_10_1025

private theorem b_12_0_12_1 : bBlock color 12 12 1 = true := b_join (k := 11) (x := 1) b_12_0_11_1 b_12_0_11_2049

private theorem c_0_0_0_12 : rowBlock 0 12 = true := row_leaf (c := 12) b_12_0_12_1

private theorem c_0_0_1_11 : rowBlock 1 11 = true := rows_combine (k := 0) (x := 11) c_0_0_0_11 c_0_0_0_12

private theorem c_0_0_2_9 : rowBlock 2 9 = true := rows_combine (k := 1) (x := 9) c_0_0_1_9 c_0_0_1_11

private theorem a_13_1_10_1 : aBlock 13 1 10 1 = true := a_join (k := 9) (x := 1) a_13_1_9_1 a_13_1_9_513

private theorem a_13_1_11_1 : aBlock 13 1 11 1 = true := a_join (k := 10) (x := 1) a_13_1_10_1 a_13_1_10_1025

private theorem a_13_1_12_1 : aBlock 13 1 12 1 = true := a_join (k := 11) (x := 1) a_13_1_11_1 a_13_1_11_2049

private theorem a_13_1_13_1 : aBlock 13 1 13 1 = true := a_join (k := 12) (x := 1) a_13_1_12_1 a_13_1_12_4097

private theorem a_13_1_14_1 : aBlock 13 1 14 1 = true := a_join (k := 13) (x := 1) a_13_1_13_1 a_13_1_13_8193

private theorem a_13_1_15_1 : aBlock 13 1 15 1 = true := a_join (k := 14) (x := 1) a_13_1_14_1 a_13_1_14_16385

private theorem a_13_1_16_1 : aBlock 13 1 16 1 = true := a_join (k := 15) (x := 1) a_13_1_15_1 a_13_1_15_32769

private theorem b_13_0_0_1 : bBlock color 13 0 1 = true := b_leaf a_13_1_16_1

private theorem b_13_0_1_1 : bBlock color 13 1 1 = true := b_join (k := 0) (x := 1) b_13_0_0_1 b_13_0_0_2

private theorem b_13_0_2_1 : bBlock color 13 2 1 = true := b_join (k := 1) (x := 1) b_13_0_1_1 b_13_0_1_3

private theorem b_13_0_3_1 : bBlock color 13 3 1 = true := b_join (k := 2) (x := 1) b_13_0_2_1 b_13_0_2_5

private theorem b_13_0_4_1 : bBlock color 13 4 1 = true := b_join (k := 3) (x := 1) b_13_0_3_1 b_13_0_3_9

private theorem b_13_0_5_1 : bBlock color 13 5 1 = true := b_join (k := 4) (x := 1) b_13_0_4_1 b_13_0_4_17

private theorem b_13_0_6_1 : bBlock color 13 6 1 = true := b_join (k := 5) (x := 1) b_13_0_5_1 b_13_0_5_33

private theorem b_13_0_7_1 : bBlock color 13 7 1 = true := b_join (k := 6) (x := 1) b_13_0_6_1 b_13_0_6_65

private theorem b_13_0_8_1 : bBlock color 13 8 1 = true := b_join (k := 7) (x := 1) b_13_0_7_1 b_13_0_7_129

private theorem b_13_0_9_1 : bBlock color 13 9 1 = true := b_join (k := 8) (x := 1) b_13_0_8_1 b_13_0_8_257

private theorem b_13_0_10_1 : bBlock color 13 10 1 = true := b_join (k := 9) (x := 1) b_13_0_9_1 b_13_0_9_513

private theorem b_13_0_11_1 : bBlock color 13 11 1 = true := b_join (k := 10) (x := 1) b_13_0_10_1 b_13_0_10_1025

private theorem b_13_0_12_1 : bBlock color 13 12 1 = true := b_join (k := 11) (x := 1) b_13_0_11_1 b_13_0_11_2049

private theorem c_0_0_0_13 : rowBlock 0 13 = true := row_leaf (c := 13) b_13_0_12_1

private theorem b_14_0_1_1 : bBlock color 14 1 1 = true := b_join (k := 0) (x := 1) b_14_0_0_1 b_14_0_0_2

private theorem b_14_0_2_1 : bBlock color 14 2 1 = true := b_join (k := 1) (x := 1) b_14_0_1_1 b_14_0_1_3

private theorem b_14_0_3_1 : bBlock color 14 3 1 = true := b_join (k := 2) (x := 1) b_14_0_2_1 b_14_0_2_5

private theorem b_14_0_4_1 : bBlock color 14 4 1 = true := b_join (k := 3) (x := 1) b_14_0_3_1 b_14_0_3_9

private theorem b_14_0_5_1 : bBlock color 14 5 1 = true := b_join (k := 4) (x := 1) b_14_0_4_1 b_14_0_4_17

private theorem b_14_0_6_1 : bBlock color 14 6 1 = true := b_join (k := 5) (x := 1) b_14_0_5_1 b_14_0_5_33

private theorem b_14_0_7_1 : bBlock color 14 7 1 = true := b_join (k := 6) (x := 1) b_14_0_6_1 b_14_0_6_65

private theorem b_14_0_8_1 : bBlock color 14 8 1 = true := b_join (k := 7) (x := 1) b_14_0_7_1 b_14_0_7_129

private theorem b_14_0_9_1 : bBlock color 14 9 1 = true := b_join (k := 8) (x := 1) b_14_0_8_1 b_14_0_8_257

private theorem b_14_0_10_1 : bBlock color 14 10 1 = true := b_join (k := 9) (x := 1) b_14_0_9_1 b_14_0_9_513

private theorem b_14_0_11_1 : bBlock color 14 11 1 = true := b_join (k := 10) (x := 1) b_14_0_10_1 b_14_0_10_1025

private theorem b_14_0_12_1 : bBlock color 14 12 1 = true := b_join (k := 11) (x := 1) b_14_0_11_1 b_14_0_11_2049

private theorem c_0_0_0_14 : rowBlock 0 14 = true := row_leaf (c := 14) b_14_0_12_1

private theorem c_0_0_1_13 : rowBlock 1 13 = true := rows_combine (k := 0) (x := 13) c_0_0_0_13 c_0_0_0_14

private theorem b_15_0_1_1 : bBlock color 15 1 1 = true := b_join (k := 0) (x := 1) b_15_0_0_1 b_15_0_0_2

private theorem b_15_0_2_1 : bBlock color 15 2 1 = true := b_join (k := 1) (x := 1) b_15_0_1_1 b_15_0_1_3

private theorem b_15_0_3_1 : bBlock color 15 3 1 = true := b_join (k := 2) (x := 1) b_15_0_2_1 b_15_0_2_5

private theorem b_15_0_4_1 : bBlock color 15 4 1 = true := b_join (k := 3) (x := 1) b_15_0_3_1 b_15_0_3_9

private theorem b_15_0_5_1 : bBlock color 15 5 1 = true := b_join (k := 4) (x := 1) b_15_0_4_1 b_15_0_4_17

private theorem b_15_0_6_1 : bBlock color 15 6 1 = true := b_join (k := 5) (x := 1) b_15_0_5_1 b_15_0_5_33

private theorem b_15_0_7_1 : bBlock color 15 7 1 = true := b_join (k := 6) (x := 1) b_15_0_6_1 b_15_0_6_65

private theorem b_15_0_8_1 : bBlock color 15 8 1 = true := b_join (k := 7) (x := 1) b_15_0_7_1 b_15_0_7_129

private theorem b_15_0_9_1 : bBlock color 15 9 1 = true := b_join (k := 8) (x := 1) b_15_0_8_1 b_15_0_8_257

private theorem b_15_0_10_1 : bBlock color 15 10 1 = true := b_join (k := 9) (x := 1) b_15_0_9_1 b_15_0_9_513

private theorem b_15_0_11_1 : bBlock color 15 11 1 = true := b_join (k := 10) (x := 1) b_15_0_10_1 b_15_0_10_1025

private theorem b_15_0_12_1 : bBlock color 15 12 1 = true := b_join (k := 11) (x := 1) b_15_0_11_1 b_15_0_11_2049

private theorem c_0_0_0_15 : rowBlock 0 15 = true := row_leaf (c := 15) b_15_0_12_1

private theorem b_16_0_2_1 : bBlock color 16 2 1 = true := b_join (k := 1) (x := 1) b_16_0_1_1 b_16_0_1_3

private theorem b_16_0_3_1 : bBlock color 16 3 1 = true := b_join (k := 2) (x := 1) b_16_0_2_1 b_16_0_2_5

private theorem b_16_0_4_1 : bBlock color 16 4 1 = true := b_join (k := 3) (x := 1) b_16_0_3_1 b_16_0_3_9

private theorem b_16_0_5_1 : bBlock color 16 5 1 = true := b_join (k := 4) (x := 1) b_16_0_4_1 b_16_0_4_17

private theorem b_16_0_6_1 : bBlock color 16 6 1 = true := b_join (k := 5) (x := 1) b_16_0_5_1 b_16_0_5_33

private theorem b_16_0_7_1 : bBlock color 16 7 1 = true := b_join (k := 6) (x := 1) b_16_0_6_1 b_16_0_6_65

private theorem b_16_0_8_1 : bBlock color 16 8 1 = true := b_join (k := 7) (x := 1) b_16_0_7_1 b_16_0_7_129

private theorem b_16_0_9_1 : bBlock color 16 9 1 = true := b_join (k := 8) (x := 1) b_16_0_8_1 b_16_0_8_257

private theorem b_16_0_10_1 : bBlock color 16 10 1 = true := b_join (k := 9) (x := 1) b_16_0_9_1 b_16_0_9_513

private theorem b_16_0_11_1 : bBlock color 16 11 1 = true := b_join (k := 10) (x := 1) b_16_0_10_1 b_16_0_10_1025

private theorem b_16_0_12_1 : bBlock color 16 12 1 = true := b_join (k := 11) (x := 1) b_16_0_11_1 b_16_0_11_2049

private theorem c_0_0_0_16 : rowBlock 0 16 = true := row_leaf (c := 16) b_16_0_12_1

private theorem c_0_0_1_15 : rowBlock 1 15 = true := rows_combine (k := 0) (x := 15) c_0_0_0_15 c_0_0_0_16

private theorem c_0_0_2_13 : rowBlock 2 13 = true := rows_combine (k := 1) (x := 13) c_0_0_1_13 c_0_0_1_15

private theorem c_0_0_3_9 : rowBlock 3 9 = true := rows_combine (k := 2) (x := 9) c_0_0_2_9 c_0_0_2_13

private theorem c_0_0_4_1 : rowBlock 4 1 = true := rows_combine (k := 3) (x := 1) c_0_0_3_1 c_0_0_3_9

private theorem b_17_0_2_1 : bBlock color 17 2 1 = true := b_join (k := 1) (x := 1) b_17_0_1_1 b_17_0_1_3

private theorem b_17_0_3_1 : bBlock color 17 3 1 = true := b_join (k := 2) (x := 1) b_17_0_2_1 b_17_0_2_5

private theorem b_17_0_4_1 : bBlock color 17 4 1 = true := b_join (k := 3) (x := 1) b_17_0_3_1 b_17_0_3_9

private theorem b_17_0_5_1 : bBlock color 17 5 1 = true := b_join (k := 4) (x := 1) b_17_0_4_1 b_17_0_4_17

private theorem b_17_0_6_1 : bBlock color 17 6 1 = true := b_join (k := 5) (x := 1) b_17_0_5_1 b_17_0_5_33

private theorem b_17_0_7_1 : bBlock color 17 7 1 = true := b_join (k := 6) (x := 1) b_17_0_6_1 b_17_0_6_65

private theorem b_17_0_8_1 : bBlock color 17 8 1 = true := b_join (k := 7) (x := 1) b_17_0_7_1 b_17_0_7_129

private theorem b_17_0_9_1 : bBlock color 17 9 1 = true := b_join (k := 8) (x := 1) b_17_0_8_1 b_17_0_8_257

private theorem b_17_0_10_1 : bBlock color 17 10 1 = true := b_join (k := 9) (x := 1) b_17_0_9_1 b_17_0_9_513

private theorem b_17_0_11_1 : bBlock color 17 11 1 = true := b_join (k := 10) (x := 1) b_17_0_10_1 b_17_0_10_1025

private theorem b_17_0_12_1 : bBlock color 17 12 1 = true := b_join (k := 11) (x := 1) b_17_0_11_1 b_17_0_11_2049

private theorem c_0_0_0_17 : rowBlock 0 17 = true := row_leaf (c := 17) b_17_0_12_1

private theorem b_18_0_2_1 : bBlock color 18 2 1 = true := b_join (k := 1) (x := 1) b_18_0_1_1 b_18_0_1_3

private theorem b_18_0_3_1 : bBlock color 18 3 1 = true := b_join (k := 2) (x := 1) b_18_0_2_1 b_18_0_2_5

private theorem b_18_0_4_1 : bBlock color 18 4 1 = true := b_join (k := 3) (x := 1) b_18_0_3_1 b_18_0_3_9

private theorem b_18_0_5_1 : bBlock color 18 5 1 = true := b_join (k := 4) (x := 1) b_18_0_4_1 b_18_0_4_17

private theorem b_18_0_6_1 : bBlock color 18 6 1 = true := b_join (k := 5) (x := 1) b_18_0_5_1 b_18_0_5_33

private theorem b_18_0_7_1 : bBlock color 18 7 1 = true := b_join (k := 6) (x := 1) b_18_0_6_1 b_18_0_6_65

private theorem b_18_0_8_1 : bBlock color 18 8 1 = true := b_join (k := 7) (x := 1) b_18_0_7_1 b_18_0_7_129

private theorem b_18_0_9_1 : bBlock color 18 9 1 = true := b_join (k := 8) (x := 1) b_18_0_8_1 b_18_0_8_257

private theorem b_18_0_10_1 : bBlock color 18 10 1 = true := b_join (k := 9) (x := 1) b_18_0_9_1 b_18_0_9_513

private theorem b_18_0_11_1 : bBlock color 18 11 1 = true := b_join (k := 10) (x := 1) b_18_0_10_1 b_18_0_10_1025

private theorem b_18_0_12_1 : bBlock color 18 12 1 = true := b_join (k := 11) (x := 1) b_18_0_11_1 b_18_0_11_2049

private theorem c_0_0_0_18 : rowBlock 0 18 = true := row_leaf (c := 18) b_18_0_12_1

private theorem c_0_0_1_17 : rowBlock 1 17 = true := rows_combine (k := 0) (x := 17) c_0_0_0_17 c_0_0_0_18

private theorem b_19_0_3_1 : bBlock color 19 3 1 = true := b_join (k := 2) (x := 1) b_19_0_2_1 b_19_0_2_5

private theorem b_19_0_4_1 : bBlock color 19 4 1 = true := b_join (k := 3) (x := 1) b_19_0_3_1 b_19_0_3_9

private theorem b_19_0_5_1 : bBlock color 19 5 1 = true := b_join (k := 4) (x := 1) b_19_0_4_1 b_19_0_4_17

private theorem b_19_0_6_1 : bBlock color 19 6 1 = true := b_join (k := 5) (x := 1) b_19_0_5_1 b_19_0_5_33

private theorem b_19_0_7_1 : bBlock color 19 7 1 = true := b_join (k := 6) (x := 1) b_19_0_6_1 b_19_0_6_65

private theorem b_19_0_8_1 : bBlock color 19 8 1 = true := b_join (k := 7) (x := 1) b_19_0_7_1 b_19_0_7_129

private theorem b_19_0_9_1 : bBlock color 19 9 1 = true := b_join (k := 8) (x := 1) b_19_0_8_1 b_19_0_8_257

private theorem b_19_0_10_1 : bBlock color 19 10 1 = true := b_join (k := 9) (x := 1) b_19_0_9_1 b_19_0_9_513

private theorem b_19_0_11_1 : bBlock color 19 11 1 = true := b_join (k := 10) (x := 1) b_19_0_10_1 b_19_0_10_1025

private theorem b_19_0_12_1 : bBlock color 19 12 1 = true := b_join (k := 11) (x := 1) b_19_0_11_1 b_19_0_11_2049

private theorem c_0_0_0_19 : rowBlock 0 19 = true := row_leaf (c := 19) b_19_0_12_1

private theorem b_20_0_3_1 : bBlock color 20 3 1 = true := b_join (k := 2) (x := 1) b_20_0_2_1 b_20_0_2_5

private theorem b_20_0_4_1 : bBlock color 20 4 1 = true := b_join (k := 3) (x := 1) b_20_0_3_1 b_20_0_3_9

private theorem b_20_0_5_1 : bBlock color 20 5 1 = true := b_join (k := 4) (x := 1) b_20_0_4_1 b_20_0_4_17

private theorem b_20_0_6_1 : bBlock color 20 6 1 = true := b_join (k := 5) (x := 1) b_20_0_5_1 b_20_0_5_33

private theorem b_20_0_7_1 : bBlock color 20 7 1 = true := b_join (k := 6) (x := 1) b_20_0_6_1 b_20_0_6_65

private theorem b_20_0_8_1 : bBlock color 20 8 1 = true := b_join (k := 7) (x := 1) b_20_0_7_1 b_20_0_7_129

private theorem b_20_0_9_1 : bBlock color 20 9 1 = true := b_join (k := 8) (x := 1) b_20_0_8_1 b_20_0_8_257

private theorem b_20_0_10_1 : bBlock color 20 10 1 = true := b_join (k := 9) (x := 1) b_20_0_9_1 b_20_0_9_513

private theorem b_20_0_11_1 : bBlock color 20 11 1 = true := b_join (k := 10) (x := 1) b_20_0_10_1 b_20_0_10_1025

private theorem b_20_0_12_1 : bBlock color 20 12 1 = true := b_join (k := 11) (x := 1) b_20_0_11_1 b_20_0_11_2049

private theorem c_0_0_0_20 : rowBlock 0 20 = true := row_leaf (c := 20) b_20_0_12_1

private theorem c_0_0_1_19 : rowBlock 1 19 = true := rows_combine (k := 0) (x := 19) c_0_0_0_19 c_0_0_0_20

private theorem c_0_0_2_17 : rowBlock 2 17 = true := rows_combine (k := 1) (x := 17) c_0_0_1_17 c_0_0_1_19

private theorem b_21_0_4_1 : bBlock color 21 4 1 = true := b_join (k := 3) (x := 1) b_21_0_3_1 b_21_0_3_9

private theorem b_21_0_5_1 : bBlock color 21 5 1 = true := b_join (k := 4) (x := 1) b_21_0_4_1 b_21_0_4_17

private theorem b_21_0_6_1 : bBlock color 21 6 1 = true := b_join (k := 5) (x := 1) b_21_0_5_1 b_21_0_5_33

private theorem b_21_0_7_1 : bBlock color 21 7 1 = true := b_join (k := 6) (x := 1) b_21_0_6_1 b_21_0_6_65

private theorem b_21_0_8_1 : bBlock color 21 8 1 = true := b_join (k := 7) (x := 1) b_21_0_7_1 b_21_0_7_129

private theorem b_21_0_9_1 : bBlock color 21 9 1 = true := b_join (k := 8) (x := 1) b_21_0_8_1 b_21_0_8_257

private theorem b_21_0_10_1 : bBlock color 21 10 1 = true := b_join (k := 9) (x := 1) b_21_0_9_1 b_21_0_9_513

private theorem b_21_0_11_1 : bBlock color 21 11 1 = true := b_join (k := 10) (x := 1) b_21_0_10_1 b_21_0_10_1025

private theorem b_21_0_12_1 : bBlock color 21 12 1 = true := b_join (k := 11) (x := 1) b_21_0_11_1 b_21_0_11_2049

private theorem c_0_0_0_21 : rowBlock 0 21 = true := row_leaf (c := 21) b_21_0_12_1

private theorem b_22_0_4_1 : bBlock color 22 4 1 = true := b_join (k := 3) (x := 1) b_22_0_3_1 b_22_0_3_9

private theorem b_22_0_5_1 : bBlock color 22 5 1 = true := b_join (k := 4) (x := 1) b_22_0_4_1 b_22_0_4_17

private theorem b_22_0_6_1 : bBlock color 22 6 1 = true := b_join (k := 5) (x := 1) b_22_0_5_1 b_22_0_5_33

private theorem b_22_0_7_1 : bBlock color 22 7 1 = true := b_join (k := 6) (x := 1) b_22_0_6_1 b_22_0_6_65

private theorem b_22_0_8_1 : bBlock color 22 8 1 = true := b_join (k := 7) (x := 1) b_22_0_7_1 b_22_0_7_129

private theorem b_22_0_9_1 : bBlock color 22 9 1 = true := b_join (k := 8) (x := 1) b_22_0_8_1 b_22_0_8_257

private theorem b_22_0_10_1 : bBlock color 22 10 1 = true := b_join (k := 9) (x := 1) b_22_0_9_1 b_22_0_9_513

private theorem b_22_0_11_1 : bBlock color 22 11 1 = true := b_join (k := 10) (x := 1) b_22_0_10_1 b_22_0_10_1025

private theorem b_22_0_12_1 : bBlock color 22 12 1 = true := b_join (k := 11) (x := 1) b_22_0_11_1 b_22_0_11_2049

private theorem c_0_0_0_22 : rowBlock 0 22 = true := row_leaf (c := 22) b_22_0_12_1

private theorem c_0_0_1_21 : rowBlock 1 21 = true := rows_combine (k := 0) (x := 21) c_0_0_0_21 c_0_0_0_22

private theorem b_23_0_5_1 : bBlock color 23 5 1 = true := b_join (k := 4) (x := 1) b_23_0_4_1 b_23_0_4_17

private theorem b_23_0_6_1 : bBlock color 23 6 1 = true := b_join (k := 5) (x := 1) b_23_0_5_1 b_23_0_5_33

private theorem b_23_0_7_1 : bBlock color 23 7 1 = true := b_join (k := 6) (x := 1) b_23_0_6_1 b_23_0_6_65

private theorem b_23_0_8_1 : bBlock color 23 8 1 = true := b_join (k := 7) (x := 1) b_23_0_7_1 b_23_0_7_129

private theorem b_23_0_9_1 : bBlock color 23 9 1 = true := b_join (k := 8) (x := 1) b_23_0_8_1 b_23_0_8_257

private theorem b_23_0_10_1 : bBlock color 23 10 1 = true := b_join (k := 9) (x := 1) b_23_0_9_1 b_23_0_9_513

private theorem b_23_0_11_1 : bBlock color 23 11 1 = true := b_join (k := 10) (x := 1) b_23_0_10_1 b_23_0_10_1025

private theorem b_23_0_12_1 : bBlock color 23 12 1 = true := b_join (k := 11) (x := 1) b_23_0_11_1 b_23_0_11_2049

private theorem c_0_0_0_23 : rowBlock 0 23 = true := row_leaf (c := 23) b_23_0_12_1

private theorem c_0_0_1_23 : rowBlock 1 23 = true := rows_combine (k := 0) (x := 23) c_0_0_0_23 c_0_0_0_24

private theorem c_0_0_2_21 : rowBlock 2 21 = true := rows_combine (k := 1) (x := 21) c_0_0_1_21 c_0_0_1_23

private theorem c_0_0_3_17 : rowBlock 3 17 = true := rows_combine (k := 2) (x := 17) c_0_0_2_17 c_0_0_2_21

private theorem c_0_0_1_25 : rowBlock 1 25 = true := rows_combine (k := 0) (x := 25) c_0_0_0_25 c_0_0_0_26

private theorem c_0_0_1_27 : rowBlock 1 27 = true := rows_combine (k := 0) (x := 27) c_0_0_0_27 c_0_0_0_28

private theorem c_0_0_2_25 : rowBlock 2 25 = true := rows_combine (k := 1) (x := 25) c_0_0_1_25 c_0_0_1_27

private theorem c_0_0_1_29 : rowBlock 1 29 = true := rows_combine (k := 0) (x := 29) c_0_0_0_29 c_0_0_0_30

private theorem c_0_0_1_31 : rowBlock 1 31 = true := rows_combine (k := 0) (x := 31) c_0_0_0_31 c_0_0_0_32

private theorem c_0_0_2_29 : rowBlock 2 29 = true := rows_combine (k := 1) (x := 29) c_0_0_1_29 c_0_0_1_31

private theorem c_0_0_3_25 : rowBlock 3 25 = true := rows_combine (k := 2) (x := 25) c_0_0_2_25 c_0_0_2_29

private theorem c_0_0_4_17 : rowBlock 4 17 = true := rows_combine (k := 3) (x := 17) c_0_0_3_17 c_0_0_3_25

private theorem c_0_0_5_1 : rowBlock 5 1 = true := rows_combine (k := 4) (x := 1) c_0_0_4_1 c_0_0_4_17

private theorem c_0_0_1_33 : rowBlock 1 33 = true := rows_combine (k := 0) (x := 33) c_0_0_0_33 c_0_0_0_34

private theorem c_0_0_2_33 : rowBlock 2 33 = true := rows_combine (k := 1) (x := 33) c_0_0_1_33 c_0_0_1_35

private theorem c_0_0_2_37 : rowBlock 2 37 = true := rows_combine (k := 1) (x := 37) c_0_0_1_37 c_0_0_1_39

private theorem c_0_0_3_33 : rowBlock 3 33 = true := rows_combine (k := 2) (x := 33) c_0_0_2_33 c_0_0_2_37

private theorem c_0_0_2_41 : rowBlock 2 41 = true := rows_combine (k := 1) (x := 41) c_0_0_1_41 c_0_0_1_43

private theorem c_0_0_2_45 : rowBlock 2 45 = true := rows_combine (k := 1) (x := 45) c_0_0_1_45 c_0_0_1_47

private theorem c_0_0_3_41 : rowBlock 3 41 = true := rows_combine (k := 2) (x := 41) c_0_0_2_41 c_0_0_2_45

private theorem c_0_0_4_33 : rowBlock 4 33 = true := rows_combine (k := 3) (x := 33) c_0_0_3_33 c_0_0_3_41

private theorem c_0_0_2_49 : rowBlock 2 49 = true := rows_combine (k := 1) (x := 49) c_0_0_1_49 c_0_0_1_51

private theorem c_0_0_3_49 : rowBlock 3 49 = true := rows_combine (k := 2) (x := 49) c_0_0_2_49 c_0_0_2_53

private theorem c_0_0_3_57 : rowBlock 3 57 = true := rows_combine (k := 2) (x := 57) c_0_0_2_57 c_0_0_2_61

private theorem c_0_0_4_49 : rowBlock 4 49 = true := rows_combine (k := 3) (x := 49) c_0_0_3_49 c_0_0_3_57

private theorem c_0_0_5_33 : rowBlock 5 33 = true := rows_combine (k := 4) (x := 33) c_0_0_4_33 c_0_0_4_49

private theorem c_0_0_6_1 : rowBlock 6 1 = true := rows_combine (k := 5) (x := 1) c_0_0_5_1 c_0_0_5_33

private theorem c_0_0_3_65 : rowBlock 3 65 = true := rows_combine (k := 2) (x := 65) c_0_0_2_65 c_0_0_2_69

private theorem c_0_0_4_65 : rowBlock 4 65 = true := rows_combine (k := 3) (x := 65) c_0_0_3_65 c_0_0_3_73

private theorem c_0_0_4_81 : rowBlock 4 81 = true := rows_combine (k := 3) (x := 81) c_0_0_3_81 c_0_0_3_89

private theorem c_0_0_5_65 : rowBlock 5 65 = true := rows_combine (k := 4) (x := 65) c_0_0_4_65 c_0_0_4_81

private theorem c_0_0_4_97 : rowBlock 4 97 = true := rows_combine (k := 3) (x := 97) c_0_0_3_97 c_0_0_3_105

private theorem c_0_0_5_97 : rowBlock 5 97 = true := rows_combine (k := 4) (x := 97) c_0_0_4_97 c_0_0_4_113

private theorem c_0_0_6_65 : rowBlock 6 65 = true := rows_combine (k := 5) (x := 65) c_0_0_5_65 c_0_0_5_97

private theorem c_0_0_7_1 : rowBlock 7 1 = true := rows_combine (k := 6) (x := 1) c_0_0_6_1 c_0_0_6_65

private theorem c_0_0_5_129 : rowBlock 5 129 = true := rows_combine (k := 4) (x := 129) c_0_0_4_129 c_0_0_4_145

private theorem c_0_0_6_129 : rowBlock 6 129 = true := rows_combine (k := 5) (x := 129) c_0_0_5_129 c_0_0_5_161

private theorem c_0_0_7_129 : rowBlock 7 129 = true := rows_combine (k := 6) (x := 129) c_0_0_6_129 c_0_0_6_193

private theorem c_0_0_8_1 : rowBlock 8 1 = true := rows_combine (k := 7) (x := 1) c_0_0_7_1 c_0_0_7_129

private theorem c_0_0_9_1 : rowBlock 9 1 = true := rows_combine (k := 8) (x := 1) c_0_0_8_1 c_0_0_8_257

private theorem c_0_0_10_1 : rowBlock 10 1 = true := rows_combine (k := 9) (x := 1) c_0_0_9_1 c_0_0_9_513

private theorem checked_row (c : ℕ) (pos : 0 < c) (hi : c ≤ 630) : checkC color c = true :=
  scan_spec (fits := fun _ => true) (pred := checkC color) (lo := 1) (i := c) (depth := 10)
    c_0_0_10_1 pos (by norm_num; omega) (fun _ _ => rfl)

/-- Every pair of positive consecutive cubefull integers starts above one hundred trillion. -/
theorem no_pair_le_hundred_trillion {n : ℕ} (hn : 0 < n) (hle : n ≤ 100000000000000)
    (f : Cubefull n) (g : Cubefull (n+1)) : False := by
  have table {v : ℕ} (pos : 0 < v) (le : v ≤ limit) (full : Cubefull v) : mark color v = true := by
    obtain ⟨a,b,c,ha,hb,hc,rfl⟩ := exists_power_product pos full
    rw [Nat.mul_assoc] at le ⊢
    exact from_checks color checked_row ha hb hc le
  apply incompatible color n
  · exact table hn (by dsimp [limit]; omega) f
  · exact table (by omega) (by dsimp [limit]; omega) g

/-- The former trillion bound follows from the larger checked interval. -/
theorem no_pair_le_trillion {n : ℕ} (hn : 0 < n) (hle : n ≤ 1000000000000)
    (f : Cubefull n) (g : Cubefull (n+1)) : False :=
  no_pair_le_hundred_trillion hn (by omega) f g

end CubeCheck

#print axioms CubeCheck.no_pair_le_hundred_trillion
