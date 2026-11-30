import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H4_R1_H3_R2
import Mathlib

namespace R45H1Direct

private def g8Mask : Nat := 59186376
private def g16Mask : Nat := 0xcb94e332f53ae143a3b6933356490b
private def edgeBit (m i j : Nat) : Bool := m.testBit (j * (j - 1) / 2 + i)
private def symEdge (m i j : Nat) : Bool := if i < j then edgeBit m i j else edgeBit m j i

private def IsAuto (n m : Nat) (p : Fin n → Fin n) : Prop :=
  Function.Injective p ∧ ∀ i j : Fin n, i ≠ j → symEdge m (p i).val (p j).val = symEdge m i.val j.val

private def HasClique (r : Fin 8 → Fin 16 → Bool) : Prop :=
  ∃ (c : Bool) (s : Finset (Fin 8)) (t : Finset (Fin 16)),
    s.card + t.card = (if c then 4 else 5) ∧
    (∀ i ∈ s, ∀ j ∈ s, i < j → edgeBit g8Mask i.val j.val = c) ∧
    (∀ i ∈ t, ∀ j ∈ t, i < j → edgeBit g16Mask i.val j.val = c) ∧
    ∀ i ∈ s, ∀ j ∈ t, r i j = c

private def T_G16_LO : Nat := 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffeffffffffffffffffffffffffffffffffffffffffff7fff7ffffffbffff7efb7effffffffffffffffffffffffffffffffffffffffffffffffffbfffbfffbeffbefffffffffffffefffffffffffffffeffffffffffff7ffe7fffbffbbfff3efa3efffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffefffffffbffdfffdbfffffffbffdfffdbfffffffbff5fff5bfffffbfbff5efb5affffffffffffffffffffffffbfffbffffffffdfffffffdffffbffdbfbfbebdbefffffffbffdffedbfffffffbbfdfbedbfffffdfbff5ffc5bffbff9bbbf1eb81afffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffef7fefffffffffffffffffffffffffffff7ffffffffffff7fff7ffffffbffff7ef37efffffffdfffffffdffefffedffeff7edfffffffdfffffffdffafffadffaef7acfffffffdfffffefdffefffedffeff6edefffeffdef7fee7defafebadef2ee22cfffffff7fffffff7fffffff7fffff7f7fffffff77fff7ff7fffffff77ffe77f6fffffff3ffdfffd3dfffdff3dfdfd7d3fffffff37f5f7f53dfffdbf35f5e5352fffffff5fffffff5ffefffe5bfefb7e5fffffdf57fff7df5ffaffda53fae35a4fffffff1ffdffed1dfefdfe19fcf96c1efffedf16f5f6c51cfafc9a10f0e0000
private def T_G16_HI : Nat := 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffefffffffeffffffdfffffffdfffffffdeffffffdeeffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffeffeffffffffffffffdfffffffffffffffdfffffffffffffffdfffffffffefffefdeffffffffffffffffffff7fffffff7ffffffffffffffffffffffb7ffbeffb6ffafffffffff7fff7dfffff7feff7ff77cffffffdfff7fff5dffffb7debe7fb65caffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffdffefffffffffffffffffffffffffff7fff7ffffffffffffdfffbfffbfffbff79ff6fffffffffffffffffffffffffefffeffffffffffffffdffffffffffffeffdefeffffffffffffffffffffffeffef7fee7ff7ffd7fff7fdd7fbf7fbd6fbe779c66fffffffffffffffffffffffffffffffffffffffdffffdffdfffffffdefffcffcfffffbfffffffbdffffffbfffff7fbd7fffffbfdffffdbddbfffbbfdaff78bd4ffffffffffbfffbfffff7ffffebf7ebffffffffdffbfdfbdfffb7ff9eebb4eb8fffffbfff7bff39fffff7beff6b77287ff7ff97df73fd11dbf7b3969a6330000
private def T_B16_LO : Nat := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffdfffffffffffffffffffffff7ffffff77ff7ffffffffffffdfffffff7ffffff75ff7ffffffffffffffffffffffffffffefffffffffffffffffefffffffffffffefefffffffffffffffffffffffffffffefffffffffffffffffeffffdfffdfffdefedffffffffffffffffffffff7fffffef7fffffffffffffdfefffffff7fffffcf6fffffffffffffffffffff7f7ffff76f77f7fff7fff7ffd7eff7fd777df7f54765ffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffdfffffffffffffffbffffffffffdfffdbfffffbfffffffbfbfffffbfdffdffbd9ffffffffffffffffffffffffffffffffffffffffffffbdffbffffffdffffbdfdbffffffffffffffbfffff7ffffdf77db7ffffbffffffb9fbbffff3fdffdf31d93ffffffffffffffffffffffffffffefffffffffffffffffeffefffedffeffeecfffffffffffffffbffffffffffdffedbfffffbfffffffbfaffefdbeddfcfdac8dfffffffffbfffbffffffff7ffbffeb7ffffffffffbfbdbebfefffe5ffafbca4bfffefffefbfefbbefffe7f7ef9f66936f7feb7fef3fa93aaf6fc365cf0f00000
private def T_B16_HI : Nat := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fff7fffffffffbf7fff7fbfffffffffffffbfffffffffffffffbffffffffffffbffbbfffffffffffbffbbffffffffffffffbffffffffffffffdbffdffffffff7bff3bffffffffbf7bfd3bbdffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffff7fffffffffffffffffdfffdfffdfffdf7ffefffeff7eff7effdeffdebf5eff5e3fffffffffffffbfffffffffffffffbf7ffffffff7fbffbbf7fffffff7fbffbb77ffffffffffffbfffdfffdfffdffd9f7dfefffef77aff3af7deffdeb75afd1a35fffffffffffffffffffff7fffffff7fffffffffffffffffffffff7fffffff7fffffffffffffffffbfffff7fffffff7fbffffffff7fff7ffbfffff7bf7fff77bbffffefffffffafffffffe7ffffffa7ffffffeffffbffabffffdfe7dffbdfa3dfffffefffffffaffbffffe7fffffda7f9ffffefff7bff2bfbffdfe79f7bdd2399fffffffffffffffffdfff5fffdfff57fffffffffffefffeffdfff5fffdeff56ffffffffffffffffbddffd5ffddffd57bfefffeff7eef7eebdcffd4bf5cef542bffffefffffffaffffdffe5fffdffa57fffffeff7fbefabe7fddfe5d7f9cfa147fffeeffefffeaffaddfec5feddfc8578fefeeef67aee2ae2dcdec49658cc0000
private def T_TRIG_LO : Nat := 0xff00ff00ff00f700ff00fb00f700f300ff00ff007f007700fb00fb0073007300ff00fb00fe00f200df00db00d600d200ef00eb006e006200cb00cb0042004200ff00fe00fe00f600bf00ba00b600b200fd00fc007c007400b900b80030003000ff00fa00fe00f2009f009a0096009200ed00e8006c0060008900880000000000ff00fd00bf00b500ff00f900b700b100fd00fd003d003500f900f90031003100df00d9009e009000df00d90096009000cd00c9000c000000c900c90000000000bf00bc00be00b400bf00b800b600b000bd00bc003c003400b900b800300030009f0098009e0090009f009800960090008d0088000c0000008900880000000000ff00f700ff00f700df00d300d700d3007f0077007f0077005b00530053005300ef00e300ee00e200cf00c300c600c2006f0063006e0062004b00430042004200ef00e600ee00e6008f008200860082006d0064006c0064000900000000000000ef00e200ee00e2008f008200860082006d0060006c00600009000000000000007f0075003f0035005f005100170011007d0075003d00350059005100110011004f0041000e0000004f004100060000004d0041000c00000049004100000000002f0024002e0024000f000000060000002d0024002c00240009000000000000000f0000000e0000000f000000060000000d0000000c0000000900000000000000
private def T_TRIG_HI : Nat := 0xffffffffffffdffeffff7feffff65fe6ffffddfeffffddfeaffb0deaaff20de2ffffffcff7dfd7cebff73fc7b7d617c6ffffddcef7dfd5ceaff30dc2a7d205c2ffffffffffffdffe7eef7eef7ee65ee6fd7fdd7efd7fdd7e2c6b0c6a2c620c62f57ff54ff55fd54e3467344734461446f57fd54ef55fd54e2463044224420442ffff7bfde7df43dcffff7bede7d643c4effb49f8e7db41d8affb09e8a7d201c0ffff7bcde7df43ccbff73bc5a7d603c4effb49c8e7db41c8aff309c0a7d201c0ffbb7bb9e79b43987eab7aa966824280ed3b4938e51b41182c2b082824020000f53b7109e51b41083423300124020000e53b4108e51b41082423000024020000ffffffffdebfdebeffff7fefdeb65ea6ff7ddd7cde3ddc3caf790d688e300c20bbf7bbc792979286bbf73bc792961286bb75994492159004ab71094082100000febffebfdebfdebe7eaf7eaf5ea65ea6fc3ddc3cdc3ddc3c2c290c280c200c20b037b007901790063027300710061006b0359004901590042021000000000000fbfd7bfdc29d429cfbfd7bedc2944284eb794978c2194018ab79096882100000bbf53bc582950284bbf53bc582940284ab71094082110000ab71094082100000fab97ab9c29942987aa97aa942804280e8394838c01940182829082800000000b0313001801100003021300100000000a0310000801100002021000000000000
private def T_TRIB_LO : Nat := 0xffffffffffffefafffff7f5ffdf76d07ffff9fffffff8fafffff1f5ffdf70d07ffffbfbfffffafaffdf53d15fdf52d05f7fd97bdf7fd87adf5f51515f5f50505ffff7f7fdff34f23ffff7f5fddf34d03dffb1f7bdff30f23dffb1f5bddf30d0377ff373f57f3072375f5351555f1050157f9173957f1072155f1151155f10501ffffffffefefefafeeff6e5fece76c07f7ed97ede7ed87ade6ed064de4e50405ffffbfbfefefafafecf52c15ece52c05f7ed97ade7ed87ade4e50405e4e50405fb7e7b7ecb624b22ea7e6a5ec8624802d3681368c3600320c2680248c0600000737e333e43620322607420144060000053681328436003204060000040600000fffffffff9ffe9affedf7e5ff8d76807fedb9edbf8db888bfedb1e5bf8d30803bfbebfbeb9bea9aebc943c14b8942804b6989698b0988088b4901410b0900000ffff7f7fd9f34923fedf7e5fd8d34803dedb1e5bd8d30803dedb1e5bd8d3080337be373e11b20122349434141090000016981618109000001490141010900000fbfefbfee9eee9aeeade6a5ee8c66806f2c892c8e0c88088e2c80248e0c00000bbbebbbea9aea9aea8942814a8842804b2889288a0888088a0800000a0800000fb7e7b7ec9624922ea5e6a5ec8424802d2481248c0400000c2480248c0400000333e333e01220122201420140000000012081208000000000000000000000000
private def T_TRIB_HI : Nat := 0xff00ff00ff007f00ff00bf00ff003f00ff00bf00ef002f00df009f00cf000f00ff00ff00fb007b00fd00bd00f9003900bf00bf00ab002b009d009d0089000900ff00f700fd007500fd00b500fd003500df009700cd000500dd009500cd000500fe00f600f8007000fc00b400f80030009e009600880000009c00940088000000ff00f7007f0077007f0037007f003700f700b700670027005700170047000700fe00f6007a0072007c00340078003000b600b600220022001400140000000000ff00f7007d0075007d0035007d003500d7009700450005005500150045000500fe00f600780070007c0034007800300096009600000000001400140000000000ff00fb00ef006b00df009b00cf000b00ff00bb00ef002b00df009b00cf000b00fb00fb00eb006b00d9009900c9000900bb00bb00ab002b009900990089000900fe00f200ec006000dc009000cc000000de009200cc000000dc009000cc000000fa00f200e8006000d8009000c80000009a009200880000009800900088000000ef00e3006f0063004f0003004f000300e700a300670023004700030047000300ea00e2006a0062004800000048000000a200a200220022000000000000000000ee00e2006c0060004c0000004c000000c6008200440000004400000044000000ea00e200680060004800000048000000820082000000000000000000000000
private def TF_R_LO : Nat := 0x8000800080008000800080008000800080008000800080008000800080008000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0008800880088008800880088008800880088008800880088008800880088008800cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff008080808080808080808080808080808080808080808080808080808080808080c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f08888888888888888888888888888888888888888888888888888888888888888ccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
private def TF_R_HI : Nat := 0xffff000000000000000000000000000000000000000000000000000000000000ffffffff00000000000000000000000000000000000000000000000000000000ffff0000ffff0000000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffff000000000000ffff00000000000000000000000000000000000000000000ffffffff00000000ffffffff0000000000000000000000000000000000000000ffff0000ffff0000ffff0000ffff000000000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffff0000000000000000000000000000ffff0000000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffff0000ffff00000000000000000000ffff0000ffff00000000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
private def TF_B_LO : Nat := 0x100010001000100010001000100010001000100010001000100010001000100030003000300030003000300030003000300030003000300030003000300030005000500050005000500050005000500050005000500050005000500050005000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f00110011001100110011001100110011001100110011001100110011001100110033003300330033003300330033003300330033003300330033003300330033005500550055005500550055005500550055005500550055005500550055005500ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff0101010101010101010101010101010101010101010101010101010101010101030303030303030303030303030303030303030303030303030303030303030305050505050505050505050505050505050505050505050505050505050505050f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f111111111111111111111111111111111111111111111111111111111111111133333333333333333333333333333333333333333333333333333333333333335555555555555555555555555555555555555555555555555555555555555555ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
private def TF_B_HI : Nat := 0xffff00000000000000000000000000000000000000000000000000000000ffffffff0000000000000000000000000000000000000000000000000000ffff0000ffff000000000000000000000000000000000000000000000000ffffffffffffffff00000000000000000000000000000000000000000000ffff000000000000ffff0000000000000000000000000000000000000000ffffffff00000000ffffffff000000000000000000000000000000000000ffff0000ffff0000ffff0000ffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff0000000000000000000000000000ffff0000000000000000000000000000ffff000000000000000000000000ffffffff000000000000000000000000ffffffff00000000000000000000ffff0000ffff00000000000000000000ffff0000ffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
private def SCAT_LO : Nat := 0x10001000100010000000000000000000000010001000100000000000000000001000000010001000000000000000000000000000100010000000000000000000100010000000100000000000000000000000100000001000000000000000000010000000000010000000000000000000000000000000100000000000000000001000100010000000000000000000000000001000100000000000000000000000100000001000000000000000000000000000000010000000000000000000000010001000000000000000000000000000000010000000000000000000000000001000000000000000000000000000000000000000000000000000000000000
private def SCAT_HI : Nat := 0x1000100010001000000000000000000000001000100010000000000000000000100000001000100000000000000000000000000010001000000000000000000010001000000010000000000000000000000010000000100000000000000000001000000000001000000000000000000000000000000010000000000000000000100010001000000000000000000000000000100010000000000000000000000010000000100000000000000000000000000000001000000000000000000000001000100000000000000000000000000000001000000000000000000000000000100000000000000000000000000000000000000000000
private def MASK_256 : Nat := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
private def MASK_128 : Nat := 0xffffffffffffffffffffffffffffffff
private def COL0_MASK : Nat := 0x00010001000100010001000100010001
private def M_GATHER : Nat := 0x800040002000100008000400020001
private def M_GATHER_REV : Nat := 0x200040008001000200040008001
private def M1_0 : Nat := 0xffffffffffffffffffffffffffffffff00000000000000000000000000000000
private def M0_0 : Nat := 0xffffffffffffffffffffffffffffffff
private def M1_1 : Nat := 0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000
private def M0_1 : Nat := 0xffffffffffffffff0000000000000000ffffffffffffffff
private def M1_2 : Nat := 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000
private def M0_2 : Nat := 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
private def M1_3 : Nat := 0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000
private def M0_3 : Nat := 0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff
private def M1_4 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00
private def M0_4 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff
private def M1_5 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
private def M0_5 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
private def M1_6 : Nat := 0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc
private def M0_6 : Nat := 0x3333333333333333333333333333333333333333333333333333333333333333
private def M1_7 : Nat := 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
private def M0_7 : Nat := 0x5555555555555555555555555555555555555555555555555555555555555555

private def lk16 (T idx : Nat) : Nat :=
  Nat.land (Nat.shiftRight T (Nat.shiftLeft idx 4)) 65535

private def nbrG16 (m : Nat) : Nat :=
  Nat.lor (lk16 T_G16_LO (Nat.land m 255)) (lk16 T_G16_HI (Nat.shiftRight m 8))

private def nbrB16 (m : Nat) : Nat :=
  Nat.lor (lk16 T_B16_LO (Nat.land m 255)) (lk16 T_B16_HI (Nat.shiftRight m 8))

private def crossStepG (lo hi bit hiMask fullMask acc : Nat) : Nat :=
  match Nat.beq (Nat.land lo bit) 0 with
  | true => acc
  | false =>
    let c := Nat.land hi hiMask
    match Nat.beq c 0 with
    | true => acc
    | false => Nat.lor acc (Nat.land fullMask (lk16 T_G16_HI c))

private def crossStepB (lo hi bit hiMask fullMask acc : Nat) : Nat :=
  match Nat.beq (Nat.land lo bit) 0 with
  | true => acc
  | false =>
    let c := Nat.land hi hiMask
    match Nat.beq c 0 with
    | true => acc
    | false => Nat.lor acc (Nat.land fullMask (lk16 T_B16_HI c))

private def triG16 (m : Nat) : Nat :=
  match Nat.beq (Nat.land m (Nat.sub m 1)) 0 with
  | true => 0
  | false =>
    let lo := Nat.land m 255
    let hi := Nat.shiftRight m 8
    let base := Nat.lor (lk16 T_TRIG_LO lo) (lk16 T_TRIG_HI hi)
    match Nat.beq lo 0 || Nat.beq hi 0 with
    | true => base
    | false => crossStepG lo hi 128 184 47130 (crossStepG lo hi 64 226 57900 (crossStepG lo hi 32 83 21330 (crossStepG lo hi 16 53 13732 (crossStepG lo hi 8 150 38593 (crossStepG lo hi 4 108 27729 (crossStepG lo hi 2 201 51617 (crossStepG lo hi 1 15 3854 (base))))))))

private def triB16 (m : Nat) : Nat :=
  match Nat.beq (Nat.land m (Nat.sub m 1)) 0 with
  | true => 0
  | false =>
    let lo := Nat.land m 255
    let hi := Nat.shiftRight m 8
    let base := Nat.lor (lk16 T_TRIB_LO lo) (lk16 T_TRIB_HI hi)
    match Nat.beq lo 0 || Nat.beq hi 0 with
    | true => base
    | false => crossStepB lo hi 128 71 18277 (crossStepB lo hi 64 29 7571 (crossStepB lo hi 32 172 44173 (crossStepB lo hi 16 202 51787 (crossStepB lo hi 8 105 26934 (crossStepB lo hi 4 147 37802 (crossStepB lo hi 2 54 13916 (crossStepB lo hi 1 240 61680 (base))))))))

private def getRow (X sh : Nat) : Nat := Nat.land (Nat.shiftRight X sh) 65535

private def gatherCol (X j : Nat) : Nat :=
  Nat.land (Nat.shiftRight (Nat.mul (Nat.land (Nat.shiftRight X j) COL0_MASK) M_GATHER) 112) 255

private def scatterBase (w : Nat) : Nat :=
  Nat.lor
    (Nat.land (Nat.shiftRight SCAT_LO (Nat.shiftLeft (Nat.land w 15) 7)) MASK_128)
    (Nat.land (Nat.shiftRight SCAT_HI (Nat.shiftLeft (Nat.shiftRight w 4) 7)) MASK_128)

private def scatterCol (w j : Nat) : Nat :=
  Nat.shiftLeft (scatterBase w) j

private def nib256 (T n : Nat) : Nat :=
  Nat.land (Nat.shiftRight T (Nat.shiftLeft n 8)) MASK_256

private def mustBit (v mask bit : Nat) : Nat :=
  match Nat.beq (Nat.land v mask) 0 with | true => bit | false => 0

private def gacStep (dc valid j R_mid B_mid : Nat) (acc : Option (Nat × Nat)) : Option (Nat × Nat) :=
  match acc with
  | none => none
  | some (R, B) =>
    match Nat.beq (Nat.land dc (Nat.shiftLeft 1 j)) 0 with
    | true => some (R, B)
    | false =>
      let rc := gatherCol R_mid j
      let bc := gatherCol B_mid j
      let v := Nat.land valid (Nat.land (Nat.land (nib256 TF_R_LO (Nat.land rc 15)) (nib256 TF_R_HI (Nat.shiftRight rc 4))) (Nat.land (nib256 TF_B_LO (Nat.land bc 15)) (nib256 TF_B_HI (Nat.shiftRight bc 4))))
      match Nat.beq v 0 with
      | true => none
      | false =>
        let nr := Nat.lor
          (Nat.lor (Nat.lor (mustBit v M0_0 128) (mustBit v M0_1 64)) (Nat.lor (mustBit v M0_2 32) (mustBit v M0_3 16)))
          (Nat.lor (Nat.lor (mustBit v M0_4 8) (mustBit v M0_5 4)) (Nat.lor (mustBit v M0_6 2) (mustBit v M0_7 1)))
        let nb := Nat.lor (Nat.lor (Nat.lor (mustBit v M1_0 128) (mustBit v M1_1 64)) (Nat.lor (mustBit v M1_2 32) (mustBit v M1_3 16))) (Nat.lor (Nat.lor (mustBit v M1_4 8) (mustBit v M1_5 4)) (Nat.lor (mustBit v M1_6 2) (mustBit v M1_7 1)))
        some (Nat.lor R (scatterCol nr j), Nat.lor B (scatterCol nb j))

private def edgeStep (dr mask shU shV R : Nat) (accB : Option Nat) : Option Nat :=
  match accB with
  | none => none
  | some B =>
    match Nat.beq (Nat.land dr mask) 0 with
    | true => some B
    | false =>
      let ru := getRow R shU
      let rv := getRow R shV
      let m := Nat.land ru rv
      match Nat.beq m 0 with
      | true => some B
      | false =>
        let nb := nbrG16 m
        match Nat.beq (Nat.land m nb) 0 with
        | false => none
        | true =>
          some (Nat.lor B (Nat.lor (Nat.shiftLeft (Nat.land nb rv) shU) (Nat.shiftLeft (Nat.land nb ru) shV)))

private def ind3Step (db mask shU shV shW B : Nat) (accR : Option Nat) : Option Nat :=
  match accR with
  | none => none
  | some R =>
    match Nat.beq (Nat.land db mask) 0 with
    | true => some R
    | false =>
      let bu := getRow B shU
      let bv := getRow B shV
      let bw := getRow B shW
      let buv := Nat.land bu bv
      let a3 := Nat.land buv bw
      match Nat.beq a3 0 with
      | true => some R
      | false =>
        let nb := nbrB16 a3
        match Nat.beq (Nat.land a3 nb) 0 with
        | false => none
        | true =>
          some (Nat.lor R
            (Nat.lor (Nat.shiftLeft (Nat.land nb (Nat.land bv bw)) shU)
              (Nat.lor (Nat.shiftLeft (Nat.land nb (Nat.land bu bw)) shV)
                       (Nat.shiftLeft (Nat.land nb buv) shW))))

private def triGStep (dr bit sh R B : Nat) : Nat :=
  match Nat.beq (Nat.land dr bit) 0 with
  | true => B
  | false => Nat.lor B (Nat.shiftLeft (triG16 (getRow R sh)) sh)

private def nonEdgeStep (db mask shU shV B R : Nat) : Nat :=
  match Nat.beq (Nat.land db mask) 0 with
  | true => R
  | false =>
    let bu := getRow B shU
    let bv := getRow B shV
    let m := Nat.land bu bv
    match Nat.beq (Nat.land m (Nat.sub m 1)) 0 with
    | true => R
    | false =>
      let tc := triB16 m
      Nat.lor R (Nat.lor (Nat.shiftLeft (Nat.land tc bv) shU) (Nat.shiftLeft (Nat.land tc bu) shV))

private def foldCols16 (D : Nat) : Nat :=
  let d1 := Nat.lor D (Nat.shiftRight D 64)
  let d2 := Nat.lor d1 (Nat.shiftRight d1 32)
  Nat.land (Nat.lor d2 (Nat.shiftRight d2 16)) 65535

private def dirtyRows (D : Nat) : Nat :=
  match Nat.beq D 0 with
  | true => 0
  | false =>
    let d1 := Nat.lor D (Nat.shiftRight D 8)
    let d2 := Nat.lor d1 (Nat.shiftRight d1 4)
    let d3 := Nat.lor d2 (Nat.shiftRight d2 2)
    let d4 := Nat.land (Nat.lor d3 (Nat.shiftRight d3 1)) COL0_MASK
    Nat.land (Nat.shiftRight (Nat.mul d4 M_GATHER_REV) 105) 255

private def sweepPacked (v1 vj dr db dc R0 B0 : Nat) : Option (Nat × Nat × Nat × Nat × Nat) :=
  match edgeStep dr 144 64 112 R0 (edgeStep dr 136 48 112 R0 (edgeStep dr 72 48 96 R0 (edgeStep dr 132 32 112 R0 (edgeStep dr 68 32 96 R0 (edgeStep dr 36 32 80 R0 (edgeStep dr 66 16 96 R0 (edgeStep dr 34 16 80 R0 (edgeStep dr 18 16 64 R0 (edgeStep dr 33 0 80 R0 (edgeStep dr 17 0 64 R0 (edgeStep dr 9 0 48 R0 (some B0)))))))))))) with
  | none => none
  | some B1 =>
  match ind3Step db 224 80 96 112 B0 (ind3Step db 112 64 80 96 B0 (ind3Step db 56 48 64 80 B0 (ind3Step db 28 32 48 64 B0 (ind3Step db 14 16 32 48 B0 (ind3Step db 193 0 96 112 B0 (ind3Step db 131 0 16 112 B0 (ind3Step db 7 0 16 32 B0 (some R0)))))))) with
  | none => none
  | some R1 =>
  let B2 := triGStep dr 128 112 R0 (triGStep dr 64 96 R0 (triGStep dr 32 80 R0 (triGStep dr 16 64 R0 (triGStep dr 8 48 R0 (triGStep dr 4 32 R0 (triGStep dr 2 16 R0 (triGStep dr 1 0 R0 (B1))))))))
  let R2 := nonEdgeStep db 192 96 112 B0 (nonEdgeStep db 160 80 112 B0 (nonEdgeStep db 96 80 96 B0 (nonEdgeStep db 80 64 96 B0 (nonEdgeStep db 48 64 80 B0 (nonEdgeStep db 40 48 80 B0 (nonEdgeStep db 24 48 64 B0 (nonEdgeStep db 20 32 64 B0 (nonEdgeStep db 12 32 48 B0 (nonEdgeStep db 130 16 112 B0 (nonEdgeStep db 10 16 48 B0 (nonEdgeStep db 6 16 32 B0 (nonEdgeStep db 129 0 112 B0 (nonEdgeStep db 65 0 96 B0 (nonEdgeStep db 5 0 32 B0 (nonEdgeStep db 3 0 16 B0 (R1))))))))))))))))
  match Nat.beq (Nat.land R2 B2) 0 with
  | false => none
  | true =>
    let dcMid := Nat.lor dc (foldCols16 (Nat.lor (Nat.xor R2 R0) (Nat.xor B2 B0)))
    match Nat.beq (Nat.land dcMid 254) 0 with
    | true =>
      let xR := Nat.xor R2 R0
      let xB := Nat.xor B2 B0
      some (dirtyRows xR, dirtyRows xB, 0, R2, B2)
    | false =>
      let gacRes := gacStep dcMid vj 7 R2 B2 (gacStep dcMid vj 6 R2 B2 (gacStep dcMid vj 5 R2 B2
        (gacStep dcMid vj 4 R2 B2 (gacStep dcMid vj 3 R2 B2 (gacStep dcMid vj 2 R2 B2 (gacStep dcMid v1 1 R2 B2 (some (R2, B2))))))))
      match gacRes with
      | none => none
      | some (Rf, Bf) =>
        match Nat.beq (Nat.land Rf Bf) 0 with
        | false => none
        | true =>
          let xR := Nat.xor Rf R0
          let xB := Nat.xor Bf B0
          some (dirtyRows xR, dirtyRows xB, Nat.land (foldCols16 (Nat.lor xR xB)) 254, Rf, Bf)

private def propPacked (v1 vj : Nat) : Nat → Nat → Nat → Nat → Nat → Nat → Option (Nat × Nat × Nat × Nat × Nat)
  | 0, dr, db, dc, R, B => some (dr, db, dc, R, B)
  | cap + 1, dr, db, dc, R, B =>
    match Nat.beq (Nat.lor dr (Nat.lor db dc)) 0 with
    | true => some (0, 0, 0, R, B)
    | false =>
      match sweepPacked v1 vj dr db dc R B with
      | none => none
      | some (dr2, db2, dc2, R2, B2) => propPacked v1 vj cap dr2 db2 dc2 R2 B2

private inductive BS where
  | mk (cur rem : Nat) (rest : List Nat)

private def bsByte : BS → Nat × BS
  | .mk cur rem rest =>
    match rem with
    | 0 =>
      match rest with
      | [] => (0, .mk 0 0 [])
      | c :: cs => (Nat.land c 255, .mk (Nat.shiftRight c 8) 31 cs)
    | r + 1 => (Nat.land cur 255, .mk (Nat.shiftRight cur 8) r rest)

private def checkPacked (v1 vj cap : Nat) : Nat → Nat → Nat → Nat → Nat → Nat → BS → Bool × BS
  | 0, _, _, _, _, _, bs => (false, bs)
  | depth + 1, dr, db, dc, R, B, bs =>
    match bsByte bs with
    | (tok, bs1) =>
      match tok with
      | 0 =>
        match propPacked v1 vj cap dr db dc R B with
        | none => (true, bs1)
        | some _ => (false, bs1)
      | v + 1 =>
        match decide (v < 128) with
        | false => (false, bs1)
        | true =>
          match propPacked v1 vj cap dr db dc R B with
          | none => (true, bs1)
          | some (dr2, db2, dc2, R2, B2) =>
            let i := Nat.shiftRight v 4
            let j := Nat.land v 15
            let vbit := Nat.shiftLeft 1 v
            let ib := Nat.shiftLeft 1 i
            let jb := Nat.land (Nat.shiftLeft 1 j) 254
            match checkPacked v1 vj cap depth (Nat.lor dr2 ib) db2 (Nat.lor dc2 jb) (Nat.lor R2 vbit) B2 bs1 with
            | (false, bs2) => (false, bs2)
            | (true, bs2) => checkPacked v1 vj cap depth dr2 (Nat.lor db2 ib) (Nat.lor dc2 jb) R2 (Nat.lor B2 vbit) bs2

private def ValidRB (r : Fin 8 → Fin 16 → Bool) (R B : Nat) : Prop :=
  R < 2 ^ 128 ∧ B < 2 ^ 128 ∧
  (∀ (i : Fin 8) (j : Fin 16), R.testBit (i.val * 16 + j.val) = true → r i j = true) ∧
  (∀ (i : Fin 8) (j : Fin 16), B.testBit (i.val * 16 + j.val) = true → r i j = false)

@[simp] private lemma testBit_lor (a b k : Nat) :
    (Nat.lor a b).testBit k = (a.testBit k || b.testBit k) := Nat.testBit_or a b k

@[simp] private lemma testBit_land (a b k : Nat) :
    (Nat.land a b).testBit k = (a.testBit k && b.testBit k) := Nat.testBit_and a b k

private lemma land_lt_pow2 (x : Nat) {y n : Nat} (hy : y < 2 ^ n) :
    Nat.land x y < 2 ^ n := Nat.and_lt_two_pow x hy

private lemma lor_lt_pow2 {x y n : Nat} (hx : x < 2 ^ n) (hy : y < 2 ^ n) :
    Nat.lor x y < 2 ^ n := Nat.or_lt_two_pow hx hy

private lemma pow2_mono {a b : Nat} (h : a ≤ b) : (2 : Nat) ^ a ≤ 2 ^ b :=
  Nat.pow_le_pow_right (by decide) h

private lemma symEdge_comm (m a b : Nat) (hne : a ≠ b) :
    symEdge m a b = symEdge m b a := by
  unfold symEdge
  rcases lt_or_gt_of_ne hne with h | h
  · have h2 : ¬ (b < a) := by omega
    simp [h, h2]
  · have h2 : ¬ (a < b) := by omega
    simp [h, h2]

private lemma card_triple {α : Type*} [DecidableEq α] {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : ({a, b, c} : Finset α).card = 3 := by
  rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]

private lemma hasClique_of_sym {r : Fin 8 → Fin 16 → Bool} (c : Bool)
    (s : Finset (Fin 8)) (t : Finset (Fin 16))
    (hc : s.card + t.card = (if c then 4 else 5))
    (hs : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → symEdge g8Mask i.val j.val = c)
    (ht : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → symEdge g16Mask i.val j.val = c)
    (hst : ∀ i ∈ s, ∀ j ∈ t, r i j = c) : HasClique r := by
  refine ⟨c, s, t, hc, ?_, ?_, hst⟩
  · intro i hi j hj hij
    have h := hs i hi j hj (Fin.ne_of_lt hij)
    unfold symEdge at h
    simpa [hij] using h
  · intro i hi j hj hij
    have h := ht i hi j hj (Fin.ne_of_lt hij)
    unfold symEdge at h
    simpa [hij] using h

private lemma getRow_lt (X sh : Nat) : getRow X sh < 65536 :=
  land_lt_pow2 _ (n := 16) (by decide)

private lemma getRow_testBit (X : Nat) (u : Fin 8) (j : Fin 16) :
    (getRow X (u.val * 16)).testBit j.val = X.testBit (u.val * 16 + j.val) := by
  unfold getRow
  change ((X >>> (u.val * 16)) &&& (2 ^ 16 - 1)).testBit j.val = _
  rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one, decide_eq_true j.isLt,
      Bool.and_true, Nat.add_comm]

private lemma shiftRow_lt {m : Nat} (hm : m < 65536) (u : Fin 8) :
    Nat.shiftLeft m (u.val * 16) < 2 ^ 128 := by
  change m <<< (u.val * 16) < 2 ^ 128
  rw [Nat.shiftLeft_eq]
  calc m * 2 ^ (u.val * 16)
      < 2 ^ 16 * 2 ^ (u.val * 16) := Nat.mul_lt_mul_of_pos_right hm (by positivity)
    _ = 2 ^ (16 + u.val * 16) := (pow_add 2 16 _).symm
    _ ≤ 2 ^ 128 := pow2_mono (by have := u.isLt; omega)

private lemma shiftRow_testBit {m : Nat} (hm : m < 65536) (u i : Fin 8) (j : Fin 16)
    (h : (Nat.shiftLeft m (u.val * 16)).testBit (i.val * 16 + j.val) = true) :
    i = u ∧ m.testBit j.val = true := by
  change (m <<< (u.val * 16)).testBit (i.val * 16 + j.val) = true at h
  rw [Nat.shiftLeft_eq, Nat.testBit_mul_two_pow] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have hm' : m < 2 ^ 16 := hm
  have hlt16 : i.val * 16 + j.val - u.val * 16 < 16 := by
    by_contra hge
    have hfalse : m.testBit (i.val * 16 + j.val - u.val * 16) = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hm' (pow2_mono (by omega)))
    rw [h.2] at hfalse
    cases hfalse
  have hi : i.val = u.val := by have := j.isLt; omega
  have hj : i.val * 16 + j.val - u.val * 16 = j.val := by omega
  rw [hj] at h
  exact ⟨Fin.ext hi, h.2⟩

private lemma exists_bit_lt {n x : Nat} (hx : x < 2 ^ n) (h : Nat.beq x 0 = false) :
    ∃ p, p < n ∧ x.testBit p = true := by
  have hne : x ≠ 0 := Nat.ne_of_beq_eq_false h
  by_contra hall
  apply hne
  apply Nat.eq_of_testBit_eq
  intro w
  rw [Nat.zero_testBit]
  by_cases hw : w < n
  · cases htb : x.testBit w
    · rfl
    · exact absurd ⟨w, hw, htb⟩ hall
  · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (pow2_mono (by omega)))

private lemma validRB_lor_R {r : Fin 8 → Fin 16 → Bool} {R B X : Nat}
    (hv : ValidRB r R B) (hXlt : X < 2 ^ 128)
    (hX : ∀ (i : Fin 8) (j : Fin 16), X.testBit (i.val * 16 + j.val) = true → r i j = true) :
    ValidRB r (Nat.lor R X) B := by
  refine ⟨lor_lt_pow2 hv.1 hXlt, hv.2.1, ?_, hv.2.2.2⟩
  intro i j h
  rw [testBit_lor, Bool.or_eq_true] at h
  rcases h with h1 | h2
  · exact hv.2.2.1 i j h1
  · exact hX i j h2

private lemma validRB_lor_B {r : Fin 8 → Fin 16 → Bool} {R B X : Nat}
    (hv : ValidRB r R B) (hXlt : X < 2 ^ 128)
    (hX : ∀ (i : Fin 8) (j : Fin 16), X.testBit (i.val * 16 + j.val) = true → r i j = false) :
    ValidRB r R (Nat.lor B X) := by
  refine ⟨hv.1, lor_lt_pow2 hv.2.1 hXlt, hv.2.2.1, ?_⟩
  intro i j h
  rw [testBit_lor, Bool.or_eq_true] at h
  rcases h with h1 | h2
  · exact hv.2.2.2 i j h1
  · exact hX i j h2

private lemma validRB_conflict {r : Fin 8 → Fin 16 → Bool} {R B : Nat}
    (hv : ValidRB r R B) (hc : Nat.beq (Nat.land R B) 0 = false) : False := by
  have hlt : Nat.land R B < 2 ^ 128 := lt_of_le_of_lt Nat.and_le_left hv.1
  obtain ⟨p, hp, htb⟩ := exists_bit_lt hlt hc
  rw [testBit_land, Bool.and_eq_true] at htb
  let i : Fin 8 := ⟨p / 16, by omega⟩
  let j : Fin 16 := ⟨p % 16, by omega⟩
  have hp_eq : p = i.val * 16 + j.val := by dsimp [i, j]; omega
  rw [hp_eq] at htb
  have h1 := hv.2.2.1 i j htb.1
  have h2 := hv.2.2.2 i j htb.2
  rw [h1] at h2
  cases h2

private def checkLkNbr : Bool :=
  (List.range 256).all fun m =>
    (List.range 16).all fun j =>
      (!(lk16 T_G16_LO m).testBit j || (List.range 8).any fun k => m.testBit k && (k != j) && symEdge g16Mask k j) &&
      (!(lk16 T_G16_HI m).testBit j || (List.range 8).any fun k => m.testBit k && (8 + k != j) && symEdge g16Mask (8 + k) j) &&
      (!(lk16 T_B16_LO m).testBit j || (List.range 8).any fun k => m.testBit k && (k != j) && !symEdge g16Mask k j) &&
      (!(lk16 T_B16_HI m).testBit j || (List.range 8).any fun k => m.testBit k && (8 + k != j) && !symEdge g16Mask (8 + k) j)

private theorem checkLkNbr_ok : checkLkNbr = true := by decide +kernel

private def checkLkTri : Bool :=
  (List.range 256).all fun m =>
    (List.range 16).all fun j =>
      (!(lk16 T_TRIG_LO m).testBit j || (List.range 8).any fun a => m.testBit a && (j != a) && symEdge g16Mask a j &&
        (List.range 8).any fun b => m.testBit b && (a != b) && (j != b) && symEdge g16Mask a b && symEdge g16Mask b j) &&
      (!(lk16 T_TRIG_HI m).testBit j || (List.range 8).any fun a => m.testBit a && (j != 8 + a) && symEdge g16Mask (8 + a) j &&
        (List.range 8).any fun b => m.testBit b && (a != b) && (j != 8 + b) && symEdge g16Mask (8 + a) (8 + b) && symEdge g16Mask (8 + b) j) &&
      (!(lk16 T_TRIB_LO m).testBit j || (List.range 8).any fun a => m.testBit a && (j != a) && !symEdge g16Mask a j &&
        (List.range 8).any fun b => m.testBit b && (a != b) && (j != b) && !symEdge g16Mask a b && !symEdge g16Mask b j) &&
      (!(lk16 T_TRIB_HI m).testBit j || (List.range 8).any fun a => m.testBit a && (j != 8 + a) && !symEdge g16Mask (8 + a) j &&
        (List.range 8).any fun b => m.testBit b && (a != b) && (j != 8 + b) && !symEdge g16Mask (8 + a) (8 + b) && !symEdge g16Mask (8 + b) j)

private theorem checkLkTri_ok : checkLkTri = true := by decide +kernel

private lemma lk16_lt (T idx : Nat) : lk16 T idx < 65536 :=
  land_lt_pow2 _ (n := 16) (by decide)

private lemma lo_lt_256 (m : Nat) : Nat.land m 255 < 256 :=
  land_lt_pow2 m (n := 8) (by decide)

private lemma hi_lt_256 {m : Nat} (hm : m < 65536) : Nat.shiftRight m 8 < 256 := by
  change m >>> 8 < 256
  rw [Nat.shiftRight_eq_div_pow]
  omega

private lemma lo_testBit_eq (m : Nat) {k : Nat} (hk : k < 8) :
    (Nat.land m 255).testBit k = m.testBit k := by
  change (m &&& (2 ^ 8 - 1)).testBit k = _
  rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_true hk, Bool.and_true]

private lemma hi_testBit_eq (m k : Nat) :
    (Nat.shiftRight m 8).testBit k = m.testBit (8 + k) := by
  change (m >>> 8).testBit k = _
  rw [Nat.testBit_shiftRight]

private lemma lk_g16_hi_sound {hi : Nat} (hhi : hi < 256) (j : Fin 16)
    (h : (lk16 T_G16_HI hi).testBit j.val = true) :
    ∃ k, k < 8 ∧ hi.testBit k = true ∧ 8 + k ≠ j.val ∧ symEdge g16Mask (8 + k) j.val = true := by
  have hr := List.all_eq_true.mp (List.all_eq_true.mp checkLkNbr_ok hi (List.mem_range.mpr hhi)) j.val (List.mem_range.mpr j.isLt)
  simp only [Bool.and_eq_true] at hr
  have h2 := hr.1.1.2
  rw [h] at h2
  simp only [Bool.not_true, Bool.false_or, List.any_eq_true, List.mem_range, Bool.and_eq_true, bne_iff_ne] at h2
  obtain ⟨k, hk, hp⟩ := h2
  exact ⟨k, hk, hp.1.1, hp.1.2, hp.2⟩

private lemma lk_b16_hi_sound {hi : Nat} (hhi : hi < 256) (j : Fin 16)
    (h : (lk16 T_B16_HI hi).testBit j.val = true) :
    ∃ k, k < 8 ∧ hi.testBit k = true ∧ 8 + k ≠ j.val ∧ symEdge g16Mask (8 + k) j.val = false := by
  have hr := List.all_eq_true.mp (List.all_eq_true.mp checkLkNbr_ok hi (List.mem_range.mpr hhi)) j.val (List.mem_range.mpr j.isLt)
  simp only [Bool.and_eq_true] at hr
  have h2 := hr.2
  rw [h] at h2
  simp only [Bool.not_true, Bool.false_or, List.any_eq_true, List.mem_range, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at h2
  obtain ⟨k, hk, hp⟩ := h2
  exact ⟨k, hk, hp.1.1, hp.1.2, hp.2⟩

private lemma nbrG16_sound {m : Nat} (hm : m < 65536) (j : Fin 16)
    (h : (nbrG16 m).testBit j.val = true) :
    ∃ a : Fin 16, m.testBit a.val = true ∧ a ≠ j ∧ symEdge g16Mask a.val j.val = true := by
  unfold nbrG16 at h
  rw [testBit_lor, Bool.or_eq_true] at h
  rcases h with h1 | h2
  · have hr := List.all_eq_true.mp (List.all_eq_true.mp checkLkNbr_ok _ (List.mem_range.mpr (lo_lt_256 m))) j.val (List.mem_range.mpr j.isLt)
    simp only [Bool.and_eq_true] at hr
    have hl := hr.1.1.1
    rw [h1] at hl
    simp only [Bool.not_true, Bool.false_or, List.any_eq_true, List.mem_range, Bool.and_eq_true, bne_iff_ne] at hl
    obtain ⟨k, hk, hp⟩ := hl
    have hk_tb := hp.1.1; rw [lo_testBit_eq m hk] at hk_tb
    exact ⟨⟨k, by omega⟩, hk_tb, fun he => hp.1.2 (congrArg Fin.val he), hp.2⟩
  · obtain ⟨k, hk, hkb, hkne, hke⟩ := lk_g16_hi_sound (hi_lt_256 hm) j h2
    rw [hi_testBit_eq] at hkb
    exact ⟨⟨8 + k, by omega⟩, hkb, fun he => hkne (congrArg Fin.val he), hke⟩

private lemma nbrB16_sound {m : Nat} (hm : m < 65536) (j : Fin 16)
    (h : (nbrB16 m).testBit j.val = true) :
    ∃ a : Fin 16, m.testBit a.val = true ∧ a ≠ j ∧ symEdge g16Mask a.val j.val = false := by
  unfold nbrB16 at h
  rw [testBit_lor, Bool.or_eq_true] at h
  rcases h with h1 | h2
  · have hr := List.all_eq_true.mp (List.all_eq_true.mp checkLkNbr_ok _ (List.mem_range.mpr (lo_lt_256 m))) j.val (List.mem_range.mpr j.isLt)
    simp only [Bool.and_eq_true] at hr
    have hl := hr.1.2
    rw [h1] at hl
    simp only [Bool.not_true, Bool.false_or, List.any_eq_true, List.mem_range, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at hl
    obtain ⟨k, hk, hp⟩ := hl
    have hk_tb := hp.1.1; rw [lo_testBit_eq m hk] at hk_tb
    exact ⟨⟨k, by omega⟩, hk_tb, fun he => hp.1.2 (congrArg Fin.val he), hp.2⟩
  · obtain ⟨k, hk, hkb, hkne, hke⟩ := lk_b16_hi_sound (hi_lt_256 hm) j h2
    rw [hi_testBit_eq] at hkb
    exact ⟨⟨8 + k, by omega⟩, hkb, fun he => hkne (congrArg Fin.val he), hke⟩

private def TriProp (c : Bool) (m : Nat) (j : Fin 16) : Prop :=
  ∃ a b : Fin 16, a ≠ b ∧ j ≠ a ∧ j ≠ b ∧
    m.testBit a.val = true ∧ m.testBit b.val = true ∧
    symEdge g16Mask a.val b.val = c ∧ symEdge g16Mask a.val j.val = c ∧ symEdge g16Mask b.val j.val = c

private def checkCross (c : Bool) (u bit hiMask fullMask : Nat) : Bool :=
  decide (u < 8) && (bit == (1 <<< u)) && decide (hiMask < 256) && decide (fullMask < 65536) &&
  (List.range 8).all (fun k => !hiMask.testBit k || (symEdge g16Mask u (8 + k) == c)) &&
  (List.range 16).all (fun j => !fullMask.testBit j || ((j != u) && (symEdge g16Mask u j == c)))

private lemma land_pow2_ne_zero {x u : Nat} (h : Nat.beq (Nat.land x (1 <<< u)) 0 = false) :
    x.testBit u = true := by
  have hne : (x &&& (1 <<< u)) ≠ 0 := Nat.ne_of_beq_eq_false h
  cases hx : x.testBit u
  · exfalso; apply hne; apply Nat.eq_of_testBit_eq; intro w
    rw [Nat.zero_testBit, Nat.testBit_and, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
    by_cases hwu : u = w
    · subst hwu; simp [hx]
    · simp [hwu]
  · rfl

private lemma crossStepG_ok {m u bit hiMask fullMask acc : Nat}
    (hc : checkCross true u bit hiMask fullMask = true)
    (hacc : acc < 65536 ∧ ∀ j : Fin 16, acc.testBit j.val = true → TriProp true m j) :
    crossStepG (Nat.land m 255) (Nat.shiftRight m 8) bit hiMask fullMask acc < 65536 ∧
    ∀ j : Fin 16, (crossStepG (Nat.land m 255) (Nat.shiftRight m 8) bit hiMask fullMask acc).testBit j.val = true → TriProp true m j := by
  unfold checkCross at hc
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
  rcases hc with ⟨⟨⟨⟨⟨hu_lt, hbit_eq⟩, hhi_lt⟩, hfull_lt⟩, hhiM⟩, hfullM⟩
  subst hbit_eq
  unfold crossStepG
  cases hb1 : Nat.beq (Nat.land (Nat.land m 255) (1 <<< u)) 0 with
  | true => exact hacc
  | false =>
    dsimp only
    cases hb2 : Nat.beq (Nat.land (Nat.shiftRight m 8) hiMask) 0 with
    | true => exact hacc
    | false =>
      dsimp only
      refine ⟨lor_lt_pow2 (n := 16) hacc.1 (lt_of_le_of_lt Nat.and_le_left hfull_lt), ?_⟩
      intro j hj
      rw [testBit_lor, Bool.or_eq_true] at hj
      rcases hj with hja | hjnew
      · exact hacc.2 j hja
      · rw [testBit_land, Bool.and_eq_true] at hjnew
        have hfj := List.all_eq_true.mp hfullM j.val (List.mem_range.mpr j.isLt)
        rw [hjnew.1] at hfj
        simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hfj
        have hmu : m.testBit u = true := by
          have := land_pow2_ne_zero hb1
          rwa [lo_testBit_eq m hu_lt] at this
        have hc_lt : Nat.land (Nat.shiftRight m 8) hiMask < 256 :=
          lt_of_le_of_lt Nat.and_le_right hhi_lt
        obtain ⟨k, hk_lt, hkc, hkj, he_kj⟩ := lk_g16_hi_sound hc_lt j hjnew.2
        rw [testBit_land, Bool.and_eq_true, hi_testBit_eq] at hkc
        have hhk := List.all_eq_true.mp hhiM k (List.mem_range.mpr hk_lt)
        rw [hkc.2] at hhk
        simp only [Bool.not_true, Bool.false_or, beq_iff_eq] at hhk
        exact ⟨⟨u, by omega⟩, ⟨8 + k, by omega⟩,
          fun he => by have h := congrArg Fin.val he; dsimp at h; omega,
          fun he => hfj.1 (congrArg Fin.val he),
          fun he => hkj (congrArg Fin.val he).symm,
          hmu, hkc.1, hhk, hfj.2, he_kj⟩

private lemma crossStepB_ok {m u bit hiMask fullMask acc : Nat}
    (hc : checkCross false u bit hiMask fullMask = true)
    (hacc : acc < 65536 ∧ ∀ j : Fin 16, acc.testBit j.val = true → TriProp false m j) :
    crossStepB (Nat.land m 255) (Nat.shiftRight m 8) bit hiMask fullMask acc < 65536 ∧
    ∀ j : Fin 16, (crossStepB (Nat.land m 255) (Nat.shiftRight m 8) bit hiMask fullMask acc).testBit j.val = true → TriProp false m j := by
  unfold checkCross at hc
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
  rcases hc with ⟨⟨⟨⟨⟨hu_lt, hbit_eq⟩, hhi_lt⟩, hfull_lt⟩, hhiM⟩, hfullM⟩
  subst hbit_eq
  unfold crossStepB
  cases hb1 : Nat.beq (Nat.land (Nat.land m 255) (1 <<< u)) 0 with
  | true => exact hacc
  | false =>
    dsimp only
    cases hb2 : Nat.beq (Nat.land (Nat.shiftRight m 8) hiMask) 0 with
    | true => exact hacc
    | false =>
      dsimp only
      refine ⟨lor_lt_pow2 (n := 16) hacc.1 (lt_of_le_of_lt Nat.and_le_left hfull_lt), ?_⟩
      intro j hj
      rw [testBit_lor, Bool.or_eq_true] at hj
      rcases hj with hja | hjnew
      · exact hacc.2 j hja
      · rw [testBit_land, Bool.and_eq_true] at hjnew
        have hfj := List.all_eq_true.mp hfullM j.val (List.mem_range.mpr j.isLt)
        rw [hjnew.1] at hfj
        simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hfj
        have hmu : m.testBit u = true := by
          have := land_pow2_ne_zero hb1
          rwa [lo_testBit_eq m hu_lt] at this
        have hc_lt : Nat.land (Nat.shiftRight m 8) hiMask < 256 :=
          lt_of_le_of_lt Nat.and_le_right hhi_lt
        obtain ⟨k, hk_lt, hkc, hkj, he_kj⟩ := lk_b16_hi_sound hc_lt j hjnew.2
        rw [testBit_land, Bool.and_eq_true, hi_testBit_eq] at hkc
        have hhk := List.all_eq_true.mp hhiM k (List.mem_range.mpr hk_lt)
        rw [hkc.2] at hhk
        simp only [Bool.not_true, Bool.false_or, beq_iff_eq] at hhk
        exact ⟨⟨u, by omega⟩, ⟨8 + k, by omega⟩,
          fun he => by have h := congrArg Fin.val he; dsimp at h; omega,
          fun he => hfj.1 (congrArg Fin.val he),
          fun he => hkj (congrArg Fin.val he).symm,
          hmu, hkc.1, hhk, hfj.2, he_kj⟩

private lemma triG16_base_ok {m : Nat} (hm : m < 65536) :
    Nat.lor (lk16 T_TRIG_LO (Nat.land m 255)) (lk16 T_TRIG_HI (Nat.shiftRight m 8)) < 65536 ∧
    ∀ j : Fin 16, (Nat.lor (lk16 T_TRIG_LO (Nat.land m 255)) (lk16 T_TRIG_HI (Nat.shiftRight m 8))).testBit j.val = true → TriProp true m j := by
  refine ⟨lor_lt_pow2 (n := 16) (lk16_lt _ _) (lk16_lt _ _), ?_⟩
  intro j hj
  rw [testBit_lor, Bool.or_eq_true] at hj
  rcases hj with h1 | h2
  · have hr := List.all_eq_true.mp (List.all_eq_true.mp checkLkTri_ok _ (List.mem_range.mpr (lo_lt_256 m))) j.val (List.mem_range.mpr j.isLt)
    simp only [Bool.and_eq_true] at hr
    have hl := hr.1.1.1
    rw [h1] at hl
    simp only [Bool.not_true, Bool.false_or, List.any_eq_true, List.mem_range, Bool.and_eq_true, bne_iff_ne] at hl
    obtain ⟨a, ha_lt, ⟨⟨hma, hja⟩, he_aj⟩, b, hb_lt, ⟨⟨⟨hmb, hab⟩, hjb⟩, he_ab⟩, he_bj⟩ := hl
    rw [lo_testBit_eq m ha_lt] at hma
    rw [lo_testBit_eq m hb_lt] at hmb
    exact ⟨⟨a, by omega⟩, ⟨b, by omega⟩, fun h => hab (congrArg Fin.val h),
      fun h => hja (congrArg Fin.val h), fun h => hjb (congrArg Fin.val h), hma, hmb, he_ab, he_aj, he_bj⟩
  · have hr := List.all_eq_true.mp (List.all_eq_true.mp checkLkTri_ok _ (List.mem_range.mpr (hi_lt_256 hm))) j.val (List.mem_range.mpr j.isLt)
    simp only [Bool.and_eq_true] at hr
    have hl := hr.1.1.2
    rw [h2] at hl
    simp only [Bool.not_true, Bool.false_or, List.any_eq_true, List.mem_range, Bool.and_eq_true, bne_iff_ne] at hl
    obtain ⟨a, ha_lt, ⟨⟨hma, hja⟩, he_aj⟩, b, hb_lt, ⟨⟨⟨hmb, hab⟩, hjb⟩, he_ab⟩, he_bj⟩ := hl
    rw [hi_testBit_eq] at hma hmb
    exact ⟨⟨8 + a, by omega⟩, ⟨8 + b, by omega⟩,
      fun h => hab (by have hv := congrArg Fin.val h; dsimp at hv; omega),
      fun h => hja (congrArg Fin.val h), fun h => hjb (congrArg Fin.val h), hma, hmb, he_ab, he_aj, he_bj⟩

private lemma triB16_base_ok {m : Nat} (hm : m < 65536) :
    Nat.lor (lk16 T_TRIB_LO (Nat.land m 255)) (lk16 T_TRIB_HI (Nat.shiftRight m 8)) < 65536 ∧
    ∀ j : Fin 16, (Nat.lor (lk16 T_TRIB_LO (Nat.land m 255)) (lk16 T_TRIB_HI (Nat.shiftRight m 8))).testBit j.val = true → TriProp false m j := by
  refine ⟨lor_lt_pow2 (n := 16) (lk16_lt _ _) (lk16_lt _ _), ?_⟩
  intro j hj
  rw [testBit_lor, Bool.or_eq_true] at hj
  rcases hj with h1 | h2
  · have hr := List.all_eq_true.mp (List.all_eq_true.mp checkLkTri_ok _ (List.mem_range.mpr (lo_lt_256 m))) j.val (List.mem_range.mpr j.isLt)
    simp only [Bool.and_eq_true] at hr
    have hl := hr.1.2
    rw [h1] at hl
    simp only [Bool.not_true, Bool.false_or, List.any_eq_true, List.mem_range, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at hl
    obtain ⟨a, ha_lt, ⟨⟨hma, hja⟩, he_aj⟩, b, hb_lt, ⟨⟨⟨hmb, hab⟩, hjb⟩, he_ab⟩, he_bj⟩ := hl
    rw [lo_testBit_eq m ha_lt] at hma
    rw [lo_testBit_eq m hb_lt] at hmb
    exact ⟨⟨a, by omega⟩, ⟨b, by omega⟩, fun h => hab (congrArg Fin.val h),
      fun h => hja (congrArg Fin.val h), fun h => hjb (congrArg Fin.val h), hma, hmb, he_ab, he_aj, he_bj⟩
  · have hr := List.all_eq_true.mp (List.all_eq_true.mp checkLkTri_ok _ (List.mem_range.mpr (hi_lt_256 hm))) j.val (List.mem_range.mpr j.isLt)
    simp only [Bool.and_eq_true] at hr
    have hl := hr.2
    rw [h2] at hl
    simp only [Bool.not_true, Bool.false_or, List.any_eq_true, List.mem_range, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at hl
    obtain ⟨a, ha_lt, ⟨⟨hma, hja⟩, he_aj⟩, b, hb_lt, ⟨⟨⟨hmb, hab⟩, hjb⟩, he_ab⟩, he_bj⟩ := hl
    rw [hi_testBit_eq] at hma hmb
    exact ⟨⟨8 + a, by omega⟩, ⟨8 + b, by omega⟩,
      fun h => hab (by have hv := congrArg Fin.val h; dsimp at hv; omega),
      fun h => hja (congrArg Fin.val h), fun h => hjb (congrArg Fin.val h), hma, hmb, he_ab, he_aj, he_bj⟩

private lemma triG16_ok {m : Nat} (hm : m < 65536) :
    triG16 m < 65536 ∧ ∀ j : Fin 16, (triG16 m).testBit j.val = true → TriProp true m j := by
  unfold triG16
  cases Nat.beq (Nat.land m (Nat.sub m 1)) 0 with
  | true => dsimp only; exact ⟨by omega, fun j hj => by simp at hj⟩
  | false =>
    dsimp only
    cases (Nat.beq (Nat.land m 255) 0 || Nat.beq (Nat.shiftRight m 8) 0) with
    | true => exact triG16_base_ok hm
    | false =>
      exact crossStepG_ok (u := 7) (by decide +kernel) (crossStepG_ok (u := 6) (by decide +kernel)
        (crossStepG_ok (u := 5) (by decide +kernel) (crossStepG_ok (u := 4) (by decide +kernel)
        (crossStepG_ok (u := 3) (by decide +kernel) (crossStepG_ok (u := 2) (by decide +kernel)
        (crossStepG_ok (u := 1) (by decide +kernel) (crossStepG_ok (u := 0) (by decide +kernel)
        (triG16_base_ok hm))))))))

private lemma triB16_ok {m : Nat} (hm : m < 65536) :
    triB16 m < 65536 ∧ ∀ j : Fin 16, (triB16 m).testBit j.val = true → TriProp false m j := by
  unfold triB16
  cases Nat.beq (Nat.land m (Nat.sub m 1)) 0 with
  | true => dsimp only; exact ⟨by omega, fun j hj => by simp at hj⟩
  | false =>
    dsimp only
    cases (Nat.beq (Nat.land m 255) 0 || Nat.beq (Nat.shiftRight m 8) 0) with
    | true => exact triB16_base_ok hm
    | false =>
      exact crossStepB_ok (u := 7) (by decide +kernel) (crossStepB_ok (u := 6) (by decide +kernel)
        (crossStepB_ok (u := 5) (by decide +kernel) (crossStepB_ok (u := 4) (by decide +kernel)
        (crossStepB_ok (u := 3) (by decide +kernel) (crossStepB_ok (u := 2) (by decide +kernel)
        (crossStepB_ok (u := 1) (by decide +kernel) (crossStepB_ok (u := 0) (by decide +kernel)
        (triB16_base_ok hm))))))))

private def checkEdge8 (u v shU shV : Nat) : Bool :=
  decide (u < 8) && decide (v < 8) && (u != v) && (shU == u * 16) && (shV == v * 16) && symEdge g8Mask u v

private def checkNonEdge8 (u v shU shV : Nat) : Bool :=
  decide (u < 8) && decide (v < 8) && (u != v) && (shU == u * 16) && (shV == v * 16) && !symEdge g8Mask u v

private def checkInd3_8 (u v w shU shV shW : Nat) : Bool :=
  decide (u < 8) && decide (v < 8) && decide (w < 8) &&
  (u != v) && (u != w) && (v != w) &&
  (shU == u * 16) && (shV == v * 16) && (shW == w * 16) &&
  !symEdge g8Mask u v && !symEdge g8Mask u w && !symEdge g8Mask v w

private lemma clique22_true {r : Fin 8 → Fin 16 → Bool} {u v : Fin 8} {a j : Fin 16}
    (huv : u ≠ v) (haj : a ≠ j)
    (he8 : symEdge g8Mask u.val v.val = true) (he16 : symEdge g16Mask a.val j.val = true)
    (hua : r u a = true) (hva : r v a = true) (huj : r u j = true) (hvj : r v j = true) :
    HasClique r := by
  refine hasClique_of_sym true {u, v} {a, j} (by rw [Finset.card_pair huv, Finset.card_pair haj]; decide) ?_ ?_ ?_
  · intro x hx y hy hxy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd rfl hxy
    · exact he8
    · rw [symEdge_comm _ _ _ (Fin.val_ne_of_ne hxy)]; exact he8
    · exact absurd rfl hxy
  · intro x hx y hy hxy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd rfl hxy
    · exact he16
    · rw [symEdge_comm _ _ _ (Fin.val_ne_of_ne hxy)]; exact he16
    · exact absurd rfl hxy
  · intro x hx y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> assumption

private lemma clique32_false {r : Fin 8 → Fin 16 → Bool} {u v w : Fin 8} {a j : Fin 16}
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) (haj : a ≠ j)
    (he_uv : symEdge g8Mask u.val v.val = false)
    (he_uw : symEdge g8Mask u.val w.val = false)
    (he_vw : symEdge g8Mask v.val w.val = false)
    (he16 : symEdge g16Mask a.val j.val = false)
    (hua : r u a = false) (hva : r v a = false) (hwa : r w a = false)
    (huj : r u j = false) (hvj : r v j = false) (hwj : r w j = false) :
    HasClique r := by
  refine hasClique_of_sym false {u, v, w} {a, j}
    (by rw [card_triple huv huw hvw, Finset.card_pair haj]; decide) ?_ ?_ ?_
  · intro x hx y hy hxy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact absurd rfl hxy
    · exact he_uv
    · exact he_uw
    · rw [symEdge_comm _ _ _ (Fin.val_ne_of_ne hxy)]; exact he_uv
    · exact absurd rfl hxy
    · exact he_vw
    · rw [symEdge_comm _ _ _ (Fin.val_ne_of_ne hxy)]; exact he_uw
    · rw [symEdge_comm _ _ _ (Fin.val_ne_of_ne hxy)]; exact he_vw
    · exact absurd rfl hxy
  · intro x hx y hy hxy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd rfl hxy
    · exact he16
    · rw [symEdge_comm _ _ _ (Fin.val_ne_of_ne hxy)]; exact he16
    · exact absurd rfl hxy
  · intro x hx y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl <;> assumption

private lemma clique13_true {r : Fin 8 → Fin 16 → Bool} (u : Fin 8) {a b j : Fin 16}
    (hab : a ≠ b) (hja : j ≠ a) (hjb : j ≠ b)
    (he_ab : symEdge g16Mask a.val b.val = true)
    (he_aj : symEdge g16Mask a.val j.val = true)
    (he_bj : symEdge g16Mask b.val j.val = true)
    (hua : r u a = true) (hub : r u b = true) (huj : r u j = true) :
    HasClique r := by
  refine hasClique_of_sym true {u} {a, b, j}
    (by rw [Finset.card_singleton, card_triple hab hja.symm hjb.symm]; decide) ?_ ?_ ?_
  · intro x hx y hy hxy
    simp only [Finset.mem_singleton] at hx hy
    subst hx; subst hy; exact absurd rfl hxy
  · intro x hx y hy hxy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact absurd rfl hxy
    · exact he_ab
    · exact he_aj
    · rw [symEdge_comm _ _ _ (Fin.val_ne_of_ne hxy)]; exact he_ab
    · exact absurd rfl hxy
    · exact he_bj
    · rw [symEdge_comm _ _ _ (Fin.val_ne_of_ne hxy)]; exact he_aj
    · rw [symEdge_comm _ _ _ (Fin.val_ne_of_ne hxy)]; exact he_bj
    · exact absurd rfl hxy
  · intro x hx y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    subst hx; rcases hy with rfl | rfl | rfl <;> assumption

private lemma clique23_false {r : Fin 8 → Fin 16 → Bool} {u v : Fin 8} {a b j : Fin 16}
    (huv : u ≠ v) (hab : a ≠ b) (hja : j ≠ a) (hjb : j ≠ b)
    (he8 : symEdge g8Mask u.val v.val = false)
    (he_ab : symEdge g16Mask a.val b.val = false)
    (he_aj : symEdge g16Mask a.val j.val = false)
    (he_bj : symEdge g16Mask b.val j.val = false)
    (hua : r u a = false) (hva : r v a = false)
    (hub : r u b = false) (hvb : r v b = false)
    (huj : r u j = false) (hvj : r v j = false) :
    HasClique r := by
  refine hasClique_of_sym false {u, v} {a, b, j}
    (by rw [Finset.card_pair huv, card_triple hab hja.symm hjb.symm]; decide) ?_ ?_ ?_
  · intro x hx y hy hxy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd rfl hxy
    · exact he8
    · rw [symEdge_comm _ _ _ (Fin.val_ne_of_ne hxy)]; exact he8
    · exact absurd rfl hxy
  · intro x hx y hy hxy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact absurd rfl hxy
    · exact he_ab
    · exact he_aj
    · rw [symEdge_comm _ _ _ (Fin.val_ne_of_ne hxy)]; exact he_ab
    · exact absurd rfl hxy
    · exact he_bj
    · rw [symEdge_comm _ _ _ (Fin.val_ne_of_ne hxy)]; exact he_aj
    · rw [symEdge_comm _ _ _ (Fin.val_ne_of_ne hxy)]; exact he_bj
    · exact absurd rfl hxy
  · intro x hx y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> assumption

private def OptValidB (r : Fin 8 → Fin 16 → Bool) (R : Nat) (o : Option Nat) : Prop :=
  match o with | none => False | some B => ValidRB r R B

private def OptValidR (r : Fin 8 → Fin 16 → Bool) (B : Nat) (o : Option Nat) : Prop :=
  match o with | none => False | some R => ValidRB r R B

private lemma edgeStep_ok {r : Fin 8 → Fin 16 → Bool} (hNo : ¬ HasClique r)
    {u v dr mask shU shV R : Nat} {accB : Option Nat}
    (hc : checkEdge8 u v shU shV = true)
    (hacc : OptValidB r R accB) :
    OptValidB r R (edgeStep dr mask shU shV R accB) := by
  cases accB with
  | none => exact hacc
  | some B =>
    dsimp [OptValidB] at hacc
    unfold checkEdge8 at hc
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq] at hc
    rcases hc with ⟨⟨⟨⟨⟨hu_lt, hv_lt⟩, huv_ne⟩, hshU⟩, hshV⟩, he8⟩
    subst hshU; subst hshV
    let uf : Fin 8 := ⟨u, hu_lt⟩
    let vf : Fin 8 := ⟨v, hv_lt⟩
    have huvf : uf ≠ vf := fun h => huv_ne (congrArg Fin.val h)
    unfold edgeStep
    cases Nat.beq (Nat.land dr mask) 0 with
    | true => exact hacc
    | false =>
      dsimp only
      set ru := getRow R (uf.val * 16)
      set rv := getRow R (vf.val * 16)
      set m := Nat.land ru rv
      have hm_lt : m < 65536 := lt_of_le_of_lt Nat.and_le_left (getRow_lt _ _)
      cases Nat.beq m 0 with
      | true => exact hacc
      | false =>
        dsimp only
        cases hb : Nat.beq (Nat.land m (nbrG16 m)) 0 with
        | false =>
          dsimp [OptValidB]
          have hmn_lt : Nat.land m (nbrG16 m) < 2 ^ 16 := lt_of_le_of_lt Nat.and_le_left hm_lt
          obtain ⟨jv, hjv, htb⟩ := exists_bit_lt hmn_lt hb
          let j : Fin 16 := ⟨jv, hjv⟩
          have htb' : (Nat.land m (nbrG16 m)).testBit j.val = true := htb
          rw [testBit_land, Bool.and_eq_true] at htb'
          obtain ⟨a, hma, haj, he16⟩ := nbrG16_sound hm_lt j htb'.2
          have hmj : m.testBit j.val = true := htb'.1
          dsimp [m, ru, rv] at hma hmj
          simp only [testBit_land, Nat.testBit_and, Bool.and_eq_true, getRow_testBit] at hma hmj
          exact hNo (clique22_true huvf haj he8 he16
            (hacc.2.2.1 uf a hma.1) (hacc.2.2.1 vf a hma.2)
            (hacc.2.2.1 uf j hmj.1) (hacc.2.2.1 vf j hmj.2))
        | true =>
          dsimp [OptValidB]
          have hs1 : Nat.land (nbrG16 m) rv < 65536 := lt_of_le_of_lt Nat.and_le_right (getRow_lt _ _)
          have hs2 : Nat.land (nbrG16 m) ru < 65536 := lt_of_le_of_lt Nat.and_le_right (getRow_lt _ _)
          apply validRB_lor_B hacc (lor_lt_pow2 (shiftRow_lt hs1 uf) (shiftRow_lt hs2 vf))
          intro i j hij
          rw [testBit_lor, Bool.or_eq_true] at hij
          rcases hij with h1 | h2
          · obtain ⟨hi_eq, hjb⟩ := shiftRow_testBit hs1 uf i j h1
            subst hi_eq
            dsimp [ru, rv] at hjb
            simp only [testBit_land, Nat.testBit_and, Bool.and_eq_true, getRow_testBit] at hjb
            obtain ⟨a, hma, haj, he16⟩ := nbrG16_sound hm_lt j hjb.1
            dsimp [m, ru, rv] at hma
            simp only [testBit_land, Nat.testBit_and, Bool.and_eq_true, getRow_testBit] at hma
            cases hr : r uf j
            · rfl
            · exfalso; exact hNo (clique22_true huvf haj he8 he16
                (hacc.2.2.1 uf a hma.1) (hacc.2.2.1 vf a hma.2) hr (hacc.2.2.1 vf j hjb.2))
          · obtain ⟨hi_eq, hjb⟩ := shiftRow_testBit hs2 vf i j h2
            subst hi_eq
            dsimp [ru, rv] at hjb
            simp only [testBit_land, Nat.testBit_and, Bool.and_eq_true, getRow_testBit] at hjb
            obtain ⟨a, hma, haj, he16⟩ := nbrG16_sound hm_lt j hjb.1
            dsimp [m, ru, rv] at hma
            simp only [testBit_land, Nat.testBit_and, Bool.and_eq_true, getRow_testBit] at hma
            cases hr : r vf j
            · rfl
            · exfalso; exact hNo (clique22_true huvf haj he8 he16
                (hacc.2.2.1 uf a hma.1) (hacc.2.2.1 vf a hma.2) (hacc.2.2.1 uf j hjb.2) hr)

private lemma ind3Step_ok {r : Fin 8 → Fin 16 → Bool} (hNo : ¬ HasClique r)
    {u v w db mask shU shV shW B : Nat} {accR : Option Nat}
    (hc : checkInd3_8 u v w shU shV shW = true)
    (hacc : OptValidR r B accR) :
    OptValidR r B (ind3Step db mask shU shV shW B accR) := by
  cases accR with
  | none => exact hacc
  | some R =>
    dsimp [OptValidR] at hacc
    unfold checkInd3_8 at hc
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq, Bool.not_eq_true'] at hc
    rcases hc with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hu_lt, hv_lt⟩, hw_lt⟩, huv⟩, huw⟩, hvw⟩, hshU⟩, hshV⟩, hshW⟩, he_uv⟩, he_uw⟩, he_vw⟩
    subst hshU; subst hshV; subst hshW
    let uf : Fin 8 := ⟨u, hu_lt⟩
    let vf : Fin 8 := ⟨v, hv_lt⟩
    let wf : Fin 8 := ⟨w, hw_lt⟩
    have huvf : uf ≠ vf := fun h => huv (congrArg Fin.val h)
    have huwf : uf ≠ wf := fun h => huw (congrArg Fin.val h)
    have hvwf : vf ≠ wf := fun h => hvw (congrArg Fin.val h)
    unfold ind3Step
    cases Nat.beq (Nat.land db mask) 0 with
    | true => exact hacc
    | false =>
      dsimp only
      set bu := getRow B (uf.val * 16)
      set bv := getRow B (vf.val * 16)
      set bw := getRow B (wf.val * 16)
      set buv := Nat.land bu bv
      set a3 := Nat.land buv bw
      have ha3_lt : a3 < 65536 := lt_of_le_of_lt Nat.and_le_right (getRow_lt _ _)
      cases Nat.beq a3 0 with
      | true => exact hacc
      | false =>
        dsimp only
        cases hb : Nat.beq (Nat.land a3 (nbrB16 a3)) 0 with
        | false =>
          dsimp [OptValidR]
          have hlt : Nat.land a3 (nbrB16 a3) < 2 ^ 16 := lt_of_le_of_lt Nat.and_le_left ha3_lt
          obtain ⟨jv, hjv, htb⟩ := exists_bit_lt hlt hb
          let j : Fin 16 := ⟨jv, hjv⟩
          have htb' : (Nat.land a3 (nbrB16 a3)).testBit j.val = true := htb
          rw [testBit_land, Bool.and_eq_true] at htb'
          obtain ⟨a, ha3a, haj, he16⟩ := nbrB16_sound ha3_lt j htb'.2
          have ha3j : a3.testBit j.val = true := htb'.1
          dsimp [a3, buv, bu, bv, bw] at ha3a ha3j
          simp only [testBit_land, Nat.testBit_and, Bool.and_eq_true, getRow_testBit] at ha3a ha3j
          exact hNo (clique32_false huvf huwf hvwf haj he_uv he_uw he_vw he16
            (hacc.2.2.2 uf a ha3a.1.1) (hacc.2.2.2 vf a ha3a.1.2) (hacc.2.2.2 wf a ha3a.2)
            (hacc.2.2.2 uf j ha3j.1.1) (hacc.2.2.2 vf j ha3j.1.2) (hacc.2.2.2 wf j ha3j.2))
        | true =>
          dsimp [OptValidR]
          have hsU_lt : Nat.land (nbrB16 a3) (Nat.land bv bw) < 65536 :=
            lt_of_le_of_lt Nat.and_le_right (lt_of_le_of_lt Nat.and_le_right (getRow_lt _ _))
          have hsV_lt : Nat.land (nbrB16 a3) (Nat.land bu bw) < 65536 :=
            lt_of_le_of_lt Nat.and_le_right (lt_of_le_of_lt Nat.and_le_right (getRow_lt _ _))
          have hsW_lt : Nat.land (nbrB16 a3) buv < 65536 :=
            lt_of_le_of_lt Nat.and_le_right (lt_of_le_of_lt Nat.and_le_right (getRow_lt _ _))
          apply validRB_lor_R hacc
            (lor_lt_pow2 (shiftRow_lt hsU_lt uf) (lor_lt_pow2 (shiftRow_lt hsV_lt vf) (shiftRow_lt hsW_lt wf)))
          intro i j hij
          rw [testBit_lor, testBit_lor, Bool.or_eq_true, Bool.or_eq_true] at hij
          rcases hij with h1 | h2 | h3
          · obtain ⟨hi_eq, hjb⟩ := shiftRow_testBit hsU_lt uf i j h1
            subst hi_eq
            dsimp [bv, bw] at hjb
            simp only [testBit_land, Nat.testBit_and, Bool.and_eq_true, getRow_testBit] at hjb
            obtain ⟨a, ha3a, haj, he16⟩ := nbrB16_sound ha3_lt j hjb.1
            dsimp [a3, buv, bu, bv, bw] at ha3a
            simp only [testBit_land, Nat.testBit_and, Bool.and_eq_true, getRow_testBit] at ha3a
            cases hr : r uf j
            · exfalso; exact hNo (clique32_false huvf huwf hvwf haj he_uv he_uw he_vw he16
                (hacc.2.2.2 uf a ha3a.1.1) (hacc.2.2.2 vf a ha3a.1.2) (hacc.2.2.2 wf a ha3a.2)
                hr (hacc.2.2.2 vf j hjb.2.1) (hacc.2.2.2 wf j hjb.2.2))
            · rfl
          · obtain ⟨hi_eq, hjb⟩ := shiftRow_testBit hsV_lt vf i j h2
            subst hi_eq
            dsimp [bu, bw] at hjb
            simp only [testBit_land, Nat.testBit_and, Bool.and_eq_true, getRow_testBit] at hjb
            obtain ⟨a, ha3a, haj, he16⟩ := nbrB16_sound ha3_lt j hjb.1
            dsimp [a3, buv, bu, bv, bw] at ha3a
            simp only [testBit_land, Nat.testBit_and, Bool.and_eq_true, getRow_testBit] at ha3a
            cases hr : r vf j
            · exfalso; exact hNo (clique32_false huvf huwf hvwf haj he_uv he_uw he_vw he16
                (hacc.2.2.2 uf a ha3a.1.1) (hacc.2.2.2 vf a ha3a.1.2) (hacc.2.2.2 wf a ha3a.2)
                (hacc.2.2.2 uf j hjb.2.1) hr (hacc.2.2.2 wf j hjb.2.2))
            · rfl
          · obtain ⟨hi_eq, hjb⟩ := shiftRow_testBit hsW_lt wf i j h3
            subst hi_eq
            dsimp [buv, bu, bv] at hjb
            simp only [testBit_land, Nat.testBit_and, Bool.and_eq_true, getRow_testBit] at hjb
            obtain ⟨a, ha3a, haj, he16⟩ := nbrB16_sound ha3_lt j hjb.1
            dsimp [a3, buv, bu, bv, bw] at ha3a
            simp only [testBit_land, Nat.testBit_and, Bool.and_eq_true, getRow_testBit] at ha3a
            cases hr : r wf j
            · exfalso; exact hNo (clique32_false huvf huwf hvwf haj he_uv he_uw he_vw he16
                (hacc.2.2.2 uf a ha3a.1.1) (hacc.2.2.2 vf a ha3a.1.2) (hacc.2.2.2 wf a ha3a.2)
                (hacc.2.2.2 uf j hjb.2.1) (hacc.2.2.2 vf j hjb.2.2) hr)
            · rfl

private lemma triGStep_ok {r : Fin 8 → Fin 16 → Bool} (hNo : ¬ HasClique r)
    (u : Fin 8) {dr bit sh R B : Nat} (hsh : sh = u.val * 16)
    (hacc : ValidRB r R B) :
    ValidRB r R (triGStep dr bit sh R B) := by
  subst hsh
  unfold triGStep
  cases Nat.beq (Nat.land dr bit) 0 with
  | true => exact hacc
  | false =>
    dsimp only
    obtain ⟨ht_lt, ht_ok⟩ := triG16_ok (getRow_lt R (u.val * 16))
    apply validRB_lor_B hacc (shiftRow_lt ht_lt u)
    intro i j hij
    obtain ⟨hi_eq, hjb⟩ := shiftRow_testBit ht_lt u i j hij
    subst hi_eq
    obtain ⟨a, b, hab, hja, hjb_ne, ha, hb, e1, e2, e3⟩ := ht_ok j hjb
    rw [getRow_testBit] at ha hb
    cases hr : r i j
    · rfl
    · exfalso; exact hNo (clique13_true i hab hja hjb_ne e1 e2 e3
        (hacc.2.2.1 i a ha) (hacc.2.2.1 i b hb) hr)

private lemma nonEdgeStep_ok {r : Fin 8 → Fin 16 → Bool} (hNo : ¬ HasClique r)
    {u v db mask shU shV B0 R B : Nat}
    (hc : checkNonEdge8 u v shU shV = true)
    (hb0 : ValidRB r R B0)
    (hacc : ValidRB r R B) :
    ValidRB r (nonEdgeStep db mask shU shV B0 R) B := by
  unfold checkNonEdge8 at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq, Bool.not_eq_true'] at hc
  rcases hc with ⟨⟨⟨⟨⟨hu_lt, hv_lt⟩, huv⟩, hshU⟩, hshV⟩, he8⟩
  subst hshU; subst hshV
  let uf : Fin 8 := ⟨u, hu_lt⟩
  let vf : Fin 8 := ⟨v, hv_lt⟩
  have huvf : uf ≠ vf := fun h => huv (congrArg Fin.val h)
  unfold nonEdgeStep
  cases Nat.beq (Nat.land db mask) 0 with
  | true => exact hacc
  | false =>
    dsimp only
    set bu := getRow B0 (uf.val * 16)
    set bv := getRow B0 (vf.val * 16)
    set m := Nat.land bu bv
    have hm_lt : m < 65536 := lt_of_le_of_lt Nat.and_le_left (getRow_lt _ _)
    cases Nat.beq (Nat.land m (Nat.sub m 1)) 0 with
    | true => exact hacc
    | false =>
      dsimp only
      obtain ⟨ht_lt, ht_ok⟩ := triB16_ok hm_lt
      have hs1 : Nat.land (triB16 m) bv < 65536 := lt_of_le_of_lt Nat.and_le_left ht_lt
      have hs2 : Nat.land (triB16 m) bu < 65536 := lt_of_le_of_lt Nat.and_le_left ht_lt
      apply validRB_lor_R hacc (lor_lt_pow2 (shiftRow_lt hs1 uf) (shiftRow_lt hs2 vf))
      intro i j hij
      rw [testBit_lor, Bool.or_eq_true] at hij
      rcases hij with h1 | h2
      · obtain ⟨hi_eq, hjb⟩ := shiftRow_testBit hs1 uf i j h1
        subst hi_eq
        dsimp [bv] at hjb
        simp only [testBit_land, Nat.testBit_and, Bool.and_eq_true, getRow_testBit] at hjb
        obtain ⟨a, b, hab, hja, hjb_ne, ha, hb, e1, e2, e3⟩ := ht_ok j hjb.1
        dsimp [m, bu, bv] at ha hb
        simp only [testBit_land, Nat.testBit_and, Bool.and_eq_true, getRow_testBit] at ha hb
        cases hr : r uf j
        · exfalso; exact hNo (clique23_false huvf hab hja hjb_ne he8 e1 e2 e3
            (hb0.2.2.2 uf a ha.1) (hb0.2.2.2 vf a ha.2)
            (hb0.2.2.2 uf b hb.1) (hb0.2.2.2 vf b hb.2)
            hr (hb0.2.2.2 vf j hjb.2))
        · rfl
      · obtain ⟨hi_eq, hjb⟩ := shiftRow_testBit hs2 vf i j h2
        subst hi_eq
        dsimp [bu] at hjb
        simp only [testBit_land, Nat.testBit_and, Bool.and_eq_true, getRow_testBit] at hjb
        obtain ⟨a, b, hab, hja, hjb_ne, ha, hb, e1, e2, e3⟩ := ht_ok j hjb.1
        dsimp [m, bu, bv] at ha hb
        simp only [testBit_land, Nat.testBit_and, Bool.and_eq_true, getRow_testBit] at ha hb
        cases hr : r vf j
        · exfalso; exact hNo (clique23_false huvf hab hja hjb_ne he8 e1 e2 e3
            (hb0.2.2.2 uf a ha.1) (hb0.2.2.2 vf a ha.2)
            (hb0.2.2.2 uf b hb.1) (hb0.2.2.2 vf b hb.2)
            (hb0.2.2.2 uf j hjb.2) hr)
        · rfl

private def lexCol : List (Nat × Nat) → (Nat → Nat → Bool) → Nat
  | [], _ => 0
  | (i, j) :: t, f => (if f i j then 2 ^ t.length else 0) + lexCol t f

private def col0List : List (Nat × Nat) := (List.range 8).map fun i => (i, 0)

private def colWord (c : Fin 8 → Bool) : Nat :=
  lexCol col0List (fun i _ => c (Fin.ofNat 8 i))

private lemma packedColWord : ∀ (b0 b1 b2 b3 b4 b5 b6 b7 : Bool),
    colWord ![b0, b1, b2, b3, b4, b5, b6, b7] < 256 ∧
    ∀ i : Fin 8, (![b0, b1, b2, b3, b4, b5, b6, b7] : Fin 8 → Bool) i =
      (colWord ![b0, b1, b2, b3, b4, b5, b6, b7]).testBit (7 - i.val) := by
  decide +kernel

private lemma colWord_lt (c : Fin 8 → Bool) : colWord c < 256 := by
  have heq : (![c 0, c 1, c 2, c 3, c 4, c 5, c 6, c 7] : Fin 8 → Bool) = c := by
    funext i; fin_cases i <;> rfl
  simpa only [heq] using (packedColWord (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) (c 7)).1

private lemma colWord_testBit (c : Fin 8 → Bool) (i : Fin 8) :
    (colWord c).testBit (7 - i.val) = c i := by
  have heq : (![c 0, c 1, c 2, c 3, c 4, c 5, c 6, c 7] : Fin 8 → Bool) = c := by
    funext k; fin_cases k <;> rfl
  simpa only [heq] using ((packedColWord (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) (c 7)).2 i).symm

private def checkScatGather : Bool :=
  (List.range 256).all fun w =>
    decide (scatterBase w < 2 ^ 113) &&
    ((Nat.land (Nat.shiftRight (Nat.mul (scatterBase w) M_GATHER) 112) 255) == w) &&
    (List.range 113).all fun p =>
      (scatterBase w).testBit p == (COL0_MASK.testBit p && w.testBit (7 - p / 16))

private theorem checkScatGather_ok : checkScatGather = true := by decide +kernel

private def checkCol0Mask : Bool :=
  decide (COL0_MASK < 2 ^ 113) &&
  (List.range 113).all fun p =>
    !COL0_MASK.testBit p || ((p == (p / 16) * 16) && decide (p / 16 < 8))

private theorem checkCol0Mask_ok : checkCol0Mask = true := by decide +kernel

private lemma scatGather_props {w : Nat} (hw : w < 256) :
    scatterBase w < 2 ^ 113 ∧
    Nat.land (Nat.shiftRight (Nat.mul (scatterBase w) M_GATHER) 112) 255 = w ∧
    ∀ p, p < 113 → (scatterBase w).testBit p = (COL0_MASK.testBit p && w.testBit (7 - p / 16)) := by
  have h := List.all_eq_true.mp checkScatGather_ok w (List.mem_range.mpr hw)
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  refine ⟨h.1.1, h.1.2, fun p hp => ?_⟩
  have hp2 := List.all_eq_true.mp h.2 p (List.mem_range.mpr hp)
  exact beq_iff_eq.mp hp2

private lemma gatherCol_eq_colWord (X j : Nat) :
    gatherCol X j = colWord (fun i => X.testBit (i.val * 16 + j)) := by
  set w := colWord (fun i => X.testBit (i.val * 16 + j))
  obtain ⟨hs_lt, hmul, hs_tb⟩ := scatGather_props (colWord_lt _)
  have hcm := checkCol0Mask_ok
  unfold checkCol0Mask at hcm
  rw [Bool.and_eq_true, decide_eq_true_eq] at hcm
  suffices heq : Nat.land (Nat.shiftRight X j) COL0_MASK = scatterBase w by
    unfold gatherCol; rw [heq]; exact hmul
  apply Nat.eq_of_testBit_eq
  intro p
  by_cases hp : p < 113
  · rw [hs_tb p hp, testBit_land]
    have hsh_eq : (Nat.shiftRight X j).testBit p = X.testBit (j + p) := by
      change (X >>> j).testBit p = X.testBit (j + p)
      exact Nat.testBit_shiftRight X
    rw [hsh_eq]
    cases hcp : COL0_MASK.testBit p
    · simp
    · simp only [Bool.true_and, Bool.and_true]
      have hp_prop := List.all_eq_true.mp hcm.2 p (List.mem_range.mpr hp)
      rw [hcp] at hp_prop
      simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hp_prop
      have hwb := colWord_testBit (fun i => X.testBit (i.val * 16 + j)) ⟨p / 16, hp_prop.2⟩
      dsimp only at hwb
      rw [hwb, ← hp_prop.1, Nat.add_comm]
  · have h1 : (Nat.land (Nat.shiftRight X j) COL0_MASK).testBit p = false :=
      Nat.testBit_lt_two_pow (lt_of_le_of_lt Nat.and_le_right
        (lt_of_lt_of_le hcm.1 (pow2_mono (by omega))))
    have h2 : (scatterBase w).testBit p = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hs_lt (pow2_mono (by omega)))
    rw [h1, h2]

private lemma gatherCol_testBit (X j : Nat) (i : Fin 8) :
    (gatherCol X j).testBit (7 - i.val) = X.testBit (i.val * 16 + j) := by
  rw [gatherCol_eq_colWord, colWord_testBit]

private lemma scatterCol_lt {w j : Nat} (hw : w < 256) (hj : j < 15) :
    scatterCol w j < 2 ^ 128 := by
  unfold scatterCol
  change (scatterBase w) <<< j < 2 ^ 128
  rw [Nat.shiftLeft_eq]
  have hs := (scatGather_props hw).1
  calc scatterBase w * 2 ^ j
      < 2 ^ 113 * 2 ^ j := Nat.mul_lt_mul_of_pos_right hs (by positivity)
    _ = 2 ^ (113 + j) := (pow_add 2 113 j).symm
    _ ≤ 2 ^ 128 := pow2_mono (by omega)

private lemma scatterCol_testBit {w j : Nat} (hw : w < 256) (hj : j < 16)
    (i : Fin 8) (j0 : Fin 16)
    (h : (scatterCol w j).testBit (i.val * 16 + j0.val) = true) :
    j0.val = j ∧ w.testBit (7 - i.val) = true := by
  unfold scatterCol at h
  change ((scatterBase w) <<< j).testBit (i.val * 16 + j0.val) = true at h
  rw [Nat.shiftLeft_eq, Nat.testBit_mul_two_pow] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hs_lt, _, hs_tb⟩ := scatGather_props hw
  set p := i.val * 16 + j0.val - j
  have hp_lt : p < 113 := by
    by_contra hge
    have hf := Nat.testBit_lt_two_pow (lt_of_lt_of_le hs_lt (pow2_mono (by omega))) (i := p)
    rw [h.2] at hf; cases hf
  rw [hs_tb p hp_lt, Bool.and_eq_true] at h
  have hcm := checkCol0Mask_ok
  unfold checkCol0Mask at hcm
  rw [Bool.and_eq_true, decide_eq_true_eq] at hcm
  have hp_prop := List.all_eq_true.mp hcm.2 p (List.mem_range.mpr hp_lt)
  rw [h.2.1] at hp_prop
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hp_prop
  have hj_eq : j0.val = j := by have := j0.isLt; omega
  have hi_eq : p / 16 = i.val := by omega
  rw [hi_eq] at h
  exact ⟨hj_eq, h.2.2⟩

private def checkNib256 : Bool :=
  (List.range 256).all fun rc =>
    (List.range 256).all fun w =>
      (((nib256 TF_R_LO (Nat.land rc 15)).testBit w && (nib256 TF_R_HI (Nat.shiftRight rc 4)).testBit w) ==
        ((Nat.land w rc) == rc)) &&
      (((nib256 TF_B_LO (Nat.land rc 15)).testBit w && (nib256 TF_B_HI (Nat.shiftRight rc 4)).testBit w) ==
        ((Nat.land w rc) == 0))

private theorem checkNib256_ok : checkNib256 = true := by decide +kernel

private lemma nib_filter_mem {rc bc w : Nat} (hw : w < 256) (hrc_lt : rc < 256) (hbc_lt : bc < 256)
    (hrc : ∀ k < 8, rc.testBit k = true → w.testBit k = true)
    (hbc : ∀ k < 8, bc.testBit k = true → w.testBit k = false) :
    (Nat.land
      (Nat.land (nib256 TF_R_LO (Nat.land rc 15)) (nib256 TF_R_HI (Nat.shiftRight rc 4)))
      (Nat.land (nib256 TF_B_LO (Nat.land bc 15)) (nib256 TF_B_HI (Nat.shiftRight bc 4)))).testBit w = true := by
  have hm := checkNib256_ok
  have h2 := List.all_eq_true.mp (List.all_eq_true.mp hm rc (List.mem_range.mpr hrc_lt)) w (List.mem_range.mpr hw)
  have hb2 := List.all_eq_true.mp (List.all_eq_true.mp hm bc (List.mem_range.mpr hbc_lt)) w (List.mem_range.mpr hw)
  simp only [Bool.and_eq_true, beq_iff_eq] at h2 hb2
  have hrc8 : rc < 2 ^ 8 := hrc_lt
  have hbc8 : bc < 2 ^ 8 := hbc_lt
  have hw_rc : Nat.land w rc = rc := by
    apply Nat.eq_of_testBit_eq; intro k
    rw [testBit_land]
    by_cases hk : k < 8
    · cases hrk : rc.testBit k
      · simp
      · simp [hrc k hk hrk]
    · have hf : rc.testBit k = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hrc8 (pow2_mono (by omega)))
      simp [hf]
  have hw_bc : Nat.land w bc = 0 := by
    apply Nat.eq_of_testBit_eq; intro k
    rw [testBit_land, Nat.zero_testBit]
    by_cases hk : k < 8
    · cases hbk : bc.testBit k
      · simp
      · simp [hbc k hk hbk]
    · have hf : bc.testBit k = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hbc8 (pow2_mono (by omega)))
      simp [hf]
  have hr_ok : ((nib256 TF_R_LO (Nat.land rc 15)).testBit w && (nib256 TF_R_HI (Nat.shiftRight rc 4)).testBit w) = true := by
    rw [h2.1]; exact beq_iff_eq.mpr hw_rc
  have hb_ok : ((nib256 TF_B_LO (Nat.land bc 15)).testBit w && (nib256 TF_B_HI (Nat.shiftRight bc 4)).testBit w) = true := by
    rw [hb2.2]; exact beq_iff_eq.mpr hw_bc
  rw [Bool.and_eq_true] at hr_ok hb_ok
  simp only [testBit_land, hr_ok.1, hr_ok.2, hb_ok.1, hb_ok.2, Bool.and_self]

private lemma mustBit_lt {v mask bit : Nat} (hb : bit < 256) : mustBit v mask bit < 256 := by
  unfold mustBit; cases Nat.beq (Nat.land v mask) 0 <;> dsimp only <;> omega

private lemma mustBit_hit {v mask b p w : Nat} (hvw : v.testBit w = true)
    (hm : (mustBit v mask (1 <<< b)).testBit p = true) :
    p = b ∧ mask.testBit w = false := by
  unfold mustBit at hm
  cases hb : Nat.beq (Nat.land v mask) 0 with
  | false => rw [hb] at hm; simp at hm
  | true =>
    rw [hb] at hm; dsimp only at hm
    rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_true_eq] at hm
    have hz : (Nat.land v mask).testBit w = false := by
      rw [Nat.eq_of_beq_eq_true hb]; simp
    rw [testBit_land, hvw, Bool.true_and] at hz
    exact ⟨hm.symm, hz⟩

private def checkMustMasks : Bool :=
  (List.range 256).all fun w =>
    (M0_0.testBit w == !w.testBit 7) && (M1_0.testBit w == w.testBit 7) &&
    (M0_1.testBit w == !w.testBit 6) && (M1_1.testBit w == w.testBit 6) &&
    (M0_2.testBit w == !w.testBit 5) && (M1_2.testBit w == w.testBit 5) &&
    (M0_3.testBit w == !w.testBit 4) && (M1_3.testBit w == w.testBit 4) &&
    (M0_4.testBit w == !w.testBit 3) && (M1_4.testBit w == w.testBit 3) &&
    (M0_5.testBit w == !w.testBit 2) && (M1_5.testBit w == w.testBit 2) &&
    (M0_6.testBit w == !w.testBit 1) && (M1_6.testBit w == w.testBit 1) &&
    (M0_7.testBit w == !w.testBit 0) && (M1_7.testBit w == w.testBit 0)

private theorem checkMustMasks_ok : checkMustMasks = true := by decide +kernel

private def OptValidPair (r : Fin 8 → Fin 16 → Bool) (o : Option (Nat × Nat)) : Prop :=
  match o with | none => False | some (R, B) => ValidRB r R B

private lemma gatherCol_lt (X j : Nat) : gatherCol X j < 256 :=
  land_lt_pow2 _ (n := 8) (by decide)

private lemma gacStep_ok {r : Fin 8 → Fin 16 → Bool}
    {dc valid : Nat} (jf : Fin 16) (hj_lt : jf.val < 15)
    {R_mid B_mid : Nat} {acc : Option (Nat × Nat)}
    (hmid : ValidRB r R_mid B_mid)
    (hval : valid.testBit (colWord (fun i => r i jf)) = true)
    (hacc : OptValidPair r acc) :
    OptValidPair r (gacStep dc valid jf.val R_mid B_mid acc) := by
  cases acc with
  | none => exact hacc
  | some p =>
    rcases p with ⟨R, B⟩
    dsimp [OptValidPair] at hacc
    unfold gacStep
    cases Nat.beq (Nat.land dc (Nat.shiftLeft 1 jf.val)) 0 with
    | true => exact hacc
    | false =>
      dsimp only
      set rc := gatherCol R_mid jf.val
      set bc := gatherCol B_mid jf.val
      set w := colWord (fun i => r i jf)
      have hw_lt : w < 256 := colWord_lt _
      have hrc_w : ∀ k < 8, rc.testBit k = true → w.testBit k = true := by
        intro k hk hrk
        let i : Fin 8 := ⟨7 - k, by omega⟩
        have hk_eq : k = 7 - i.val := by dsimp [i]; omega
        rw [hk_eq] at hrk ⊢
        rw [gatherCol_testBit] at hrk
        rw [colWord_testBit]
        exact hmid.2.2.1 i jf hrk
      have hbc_w : ∀ k < 8, bc.testBit k = true → w.testBit k = false := by
        intro k hk hbk
        let i : Fin 8 := ⟨7 - k, by omega⟩
        have hk_eq : k = 7 - i.val := by dsimp [i]; omega
        rw [hk_eq] at hbk ⊢
        rw [gatherCol_testBit] at hbk
        rw [colWord_testBit]
        exact hmid.2.2.2 i jf hbk
      have hnib : (Nat.land
          (Nat.land (nib256 TF_R_LO (Nat.land rc 15)) (nib256 TF_R_HI (Nat.shiftRight rc 4)))
          (Nat.land (nib256 TF_B_LO (Nat.land bc 15)) (nib256 TF_B_HI (Nat.shiftRight bc 4)))).testBit w = true :=
        nib_filter_mem hw_lt (gatherCol_lt _ _) (gatherCol_lt _ _) hrc_w hbc_w
      set v := Nat.land valid
        (Nat.land
          (Nat.land (nib256 TF_R_LO (Nat.land rc 15)) (nib256 TF_R_HI (Nat.shiftRight rc 4)))
          (Nat.land (nib256 TF_B_LO (Nat.land bc 15)) (nib256 TF_B_HI (Nat.shiftRight bc 4))))
      have hvw : v.testBit w = true := by
        simp only [v, testBit_land, Nat.testBit_and, Bool.and_eq_true]
        simp only [testBit_land, Nat.testBit_and, Bool.and_eq_true] at hnib
        exact ⟨hval, hnib⟩
      cases hvb : Nat.beq v 0 with
      | true =>
        dsimp [OptValidPair]
        have hvz : v = 0 := Nat.eq_of_beq_eq_true hvb
        rw [hvz, Nat.zero_testBit] at hvw; cases hvw
      | false =>
        dsimp [OptValidPair]
        have hmw := List.all_eq_true.mp checkMustMasks_ok w (List.mem_range.mpr hw_lt)
        simp only [Bool.and_eq_true, beq_iff_eq] at hmw
        rcases hmw with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨m00, m10⟩, m01⟩, m11⟩, m02⟩, m12⟩, m03⟩, m13⟩, m04⟩, m14⟩, m05⟩, m15⟩, m06⟩, m16⟩, m07⟩, m17⟩
        set nr := Nat.lor (Nat.lor (Nat.lor (mustBit v M0_0 128) (mustBit v M0_1 64)) (Nat.lor (mustBit v M0_2 32) (mustBit v M0_3 16))) (Nat.lor (Nat.lor (mustBit v M0_4 8) (mustBit v M0_5 4)) (Nat.lor (mustBit v M0_6 2) (mustBit v M0_7 1)))
        set nb := Nat.lor (Nat.lor (Nat.lor (mustBit v M1_0 128) (mustBit v M1_1 64)) (Nat.lor (mustBit v M1_2 32) (mustBit v M1_3 16))) (Nat.lor (Nat.lor (mustBit v M1_4 8) (mustBit v M1_5 4)) (Nat.lor (mustBit v M1_6 2) (mustBit v M1_7 1)))
        have hnr_lt : nr < 256 :=
          lor_lt_pow2 (n := 8)
            (lor_lt_pow2 (n := 8) (lor_lt_pow2 (n := 8) (mustBit_lt (by decide)) (mustBit_lt (by decide)))
                                  (lor_lt_pow2 (n := 8) (mustBit_lt (by decide)) (mustBit_lt (by decide))))
            (lor_lt_pow2 (n := 8) (lor_lt_pow2 (n := 8) (mustBit_lt (by decide)) (mustBit_lt (by decide)))
                                  (lor_lt_pow2 (n := 8) (mustBit_lt (by decide)) (mustBit_lt (by decide))))
        have hnb_lt : nb < 256 :=
          lor_lt_pow2 (n := 8)
            (lor_lt_pow2 (n := 8) (lor_lt_pow2 (n := 8) (mustBit_lt (by decide)) (mustBit_lt (by decide)))
                                  (lor_lt_pow2 (n := 8) (mustBit_lt (by decide)) (mustBit_lt (by decide))))
            (lor_lt_pow2 (n := 8) (lor_lt_pow2 (n := 8) (mustBit_lt (by decide)) (mustBit_lt (by decide)))
                                  (lor_lt_pow2 (n := 8) (mustBit_lt (by decide)) (mustBit_lt (by decide))))
        have h1 : ValidRB r (Nat.lor R (scatterCol nr jf.val)) B := by
          apply validRB_lor_R hacc (scatterCol_lt hnr_lt hj_lt)
          intro i j0 hij
          obtain ⟨hj_eq, htb⟩ := scatterCol_testBit hnr_lt jf.isLt i j0 hij
          have hjf : j0 = jf := Fin.ext hj_eq
          subst hjf
          rw [← colWord_testBit (fun k => r k j0) i]
          simp only [nr, testBit_lor, Nat.testBit_or, Bool.or_eq_true] at htb
          rcases htb with (((h | h) | (h | h)) | ((h | h) | (h | h)))
          · obtain ⟨hp, hm0⟩ := mustBit_hit (b := 7) hvw h; rw [hp]; rw [m00, Bool.not_eq_false'] at hm0; exact hm0
          · obtain ⟨hp, hm0⟩ := mustBit_hit (b := 6) hvw h; rw [hp]; rw [m01, Bool.not_eq_false'] at hm0; exact hm0
          · obtain ⟨hp, hm0⟩ := mustBit_hit (b := 5) hvw h; rw [hp]; rw [m02, Bool.not_eq_false'] at hm0; exact hm0
          · obtain ⟨hp, hm0⟩ := mustBit_hit (b := 4) hvw h; rw [hp]; rw [m03, Bool.not_eq_false'] at hm0; exact hm0
          · obtain ⟨hp, hm0⟩ := mustBit_hit (b := 3) hvw h; rw [hp]; rw [m04, Bool.not_eq_false'] at hm0; exact hm0
          · obtain ⟨hp, hm0⟩ := mustBit_hit (b := 2) hvw h; rw [hp]; rw [m05, Bool.not_eq_false'] at hm0; exact hm0
          · obtain ⟨hp, hm0⟩ := mustBit_hit (b := 1) hvw h; rw [hp]; rw [m06, Bool.not_eq_false'] at hm0; exact hm0
          · obtain ⟨hp, hm0⟩ := mustBit_hit (b := 0) hvw h; rw [hp]; rw [m07, Bool.not_eq_false'] at hm0; exact hm0
        apply validRB_lor_B h1 (scatterCol_lt hnb_lt hj_lt)
        intro i j0 hij
        obtain ⟨hj_eq, htb⟩ := scatterCol_testBit hnb_lt jf.isLt i j0 hij
        have hjf : j0 = jf := Fin.ext hj_eq
        subst hjf
        rw [← colWord_testBit (fun k => r k j0) i]
        simp only [nb, testBit_lor, Nat.testBit_or, Bool.or_eq_true] at htb
        rcases htb with (((h | h) | (h | h)) | ((h | h) | (h | h)))
        · obtain ⟨hp, hm1⟩ := mustBit_hit (b := 7) hvw h; rw [hp]; rwa [m10] at hm1
        · obtain ⟨hp, hm1⟩ := mustBit_hit (b := 6) hvw h; rw [hp]; rwa [m11] at hm1
        · obtain ⟨hp, hm1⟩ := mustBit_hit (b := 5) hvw h; rw [hp]; rwa [m12] at hm1
        · obtain ⟨hp, hm1⟩ := mustBit_hit (b := 4) hvw h; rw [hp]; rwa [m13] at hm1
        · obtain ⟨hp, hm1⟩ := mustBit_hit (b := 3) hvw h; rw [hp]; rwa [m14] at hm1
        · obtain ⟨hp, hm1⟩ := mustBit_hit (b := 2) hvw h; rw [hp]; rwa [m15] at hm1
        · obtain ⟨hp, hm1⟩ := mustBit_hit (b := 1) hvw h; rw [hp]; rwa [m16] at hm1
        · obtain ⟨hp, hm1⟩ := mustBit_hit (b := 0) hvw h; rw [hp]; rwa [m17] at hm1

private def OptValid5 (r : Fin 8 → Fin 16 → Bool) (o : Option (Nat × Nat × Nat × Nat × Nat)) : Prop :=
  match o with | none => False | some (_, _, _, R, B) => ValidRB r R B

private lemma sweepPacked_ok {r : Fin 8 → Fin 16 → Bool} (hNo : ¬ HasClique r)
    {v1 vj dr db dc R0 B0 : Nat}
    (hv1 : v1.testBit (colWord (fun i => r i 1)) = true)
    (hvj : ∀ j : Fin 16, 2 ≤ j.val → j.val ≤ 7 → vj.testBit (colWord (fun i => r i j)) = true)
    (hv0 : ValidRB r R0 B0) :
    OptValid5 r (sweepPacked v1 vj dr db dc R0 B0) := by
  unfold sweepPacked
  have hB1 : OptValidB r R0 (edgeStep dr 144 64 112 R0 (edgeStep dr 136 48 112 R0 (edgeStep dr 72 48 96 R0 (edgeStep dr 132 32 112 R0 (edgeStep dr 68 32 96 R0 (edgeStep dr 36 32 80 R0 (edgeStep dr 66 16 96 R0 (edgeStep dr 34 16 80 R0 (edgeStep dr 18 16 64 R0 (edgeStep dr 33 0 80 R0 (edgeStep dr 17 0 64 R0 (edgeStep dr 9 0 48 R0 (some B0))))))))))))) := edgeStep_ok hNo (u := 4) (v := 7) (by decide +kernel) (edgeStep_ok hNo (u := 3) (v := 7) (by decide +kernel) (edgeStep_ok hNo (u := 3) (v := 6) (by decide +kernel) (edgeStep_ok hNo (u := 2) (v := 7) (by decide +kernel) (edgeStep_ok hNo (u := 2) (v := 6) (by decide +kernel) (edgeStep_ok hNo (u := 2) (v := 5) (by decide +kernel) (edgeStep_ok hNo (u := 1) (v := 6) (by decide +kernel) (edgeStep_ok hNo (u := 1) (v := 5) (by decide +kernel) (edgeStep_ok hNo (u := 1) (v := 4) (by decide +kernel) (edgeStep_ok hNo (u := 0) (v := 5) (by decide +kernel) (edgeStep_ok hNo (u := 0) (v := 4) (by decide +kernel) (edgeStep_ok hNo (u := 0) (v := 3) (by decide +kernel) (hv0))))))))))))
  cases hB1_eq : (edgeStep dr 144 64 112 R0 (edgeStep dr 136 48 112 R0 (edgeStep dr 72 48 96 R0 (edgeStep dr 132 32 112 R0 (edgeStep dr 68 32 96 R0 (edgeStep dr 36 32 80 R0 (edgeStep dr 66 16 96 R0 (edgeStep dr 34 16 80 R0 (edgeStep dr 18 16 64 R0 (edgeStep dr 33 0 80 R0 (edgeStep dr 17 0 64 R0 (edgeStep dr 9 0 48 R0 (some B0))))))))))))) with
  | none => rw [hB1_eq] at hB1; exact hB1
  | some B1 =>
    rw [hB1_eq] at hB1; dsimp [OptValidB] at hB1; dsimp only
    have hR1 : OptValidR r B0 (ind3Step db 224 80 96 112 B0 (ind3Step db 112 64 80 96 B0 (ind3Step db 56 48 64 80 B0 (ind3Step db 28 32 48 64 B0 (ind3Step db 14 16 32 48 B0 (ind3Step db 193 0 96 112 B0 (ind3Step db 131 0 16 112 B0 (ind3Step db 7 0 16 32 B0 (some R0))))))))) := ind3Step_ok hNo (u := 5) (v := 6) (w := 7) (by decide +kernel) (ind3Step_ok hNo (u := 4) (v := 5) (w := 6) (by decide +kernel) (ind3Step_ok hNo (u := 3) (v := 4) (w := 5) (by decide +kernel) (ind3Step_ok hNo (u := 2) (v := 3) (w := 4) (by decide +kernel) (ind3Step_ok hNo (u := 1) (v := 2) (w := 3) (by decide +kernel) (ind3Step_ok hNo (u := 0) (v := 6) (w := 7) (by decide +kernel) (ind3Step_ok hNo (u := 0) (v := 1) (w := 7) (by decide +kernel) (ind3Step_ok hNo (u := 0) (v := 1) (w := 2) (by decide +kernel) (hv0))))))))
    cases hR1_eq : (ind3Step db 224 80 96 112 B0 (ind3Step db 112 64 80 96 B0 (ind3Step db 56 48 64 80 B0 (ind3Step db 28 32 48 64 B0 (ind3Step db 14 16 32 48 B0 (ind3Step db 193 0 96 112 B0 (ind3Step db 131 0 16 112 B0 (ind3Step db 7 0 16 32 B0 (some R0))))))))) with
    | none => rw [hR1_eq] at hR1; exact hR1
    | some R1 =>
      rw [hR1_eq] at hR1; dsimp [OptValidR] at hR1; dsimp only
      have hB2 : ValidRB r R0 (triGStep dr 128 112 R0 (triGStep dr 64 96 R0 (triGStep dr 32 80 R0 (triGStep dr 16 64 R0 (triGStep dr 8 48 R0 (triGStep dr 4 32 R0 (triGStep dr 2 16 R0 (triGStep dr 1 0 R0 (B1))))))))) := triGStep_ok hNo 7 rfl (triGStep_ok hNo 6 rfl (triGStep_ok hNo 5 rfl (triGStep_ok hNo 4 rfl (triGStep_ok hNo 3 rfl (triGStep_ok hNo 2 rfl (triGStep_ok hNo 1 rfl (triGStep_ok hNo 0 rfl (hB1))))))))
      have hMid0 : ValidRB r R1 (triGStep dr 128 112 R0 (triGStep dr 64 96 R0 (triGStep dr 32 80 R0 (triGStep dr 16 64 R0 (triGStep dr 8 48 R0 (triGStep dr 4 32 R0 (triGStep dr 2 16 R0 (triGStep dr 1 0 R0 (B1))))))))) := ⟨hR1.1, hB2.2.1, hR1.2.2.1, hB2.2.2.2⟩
      have hB0_R1 : ValidRB r R1 B0 := ⟨hR1.1, hv0.2.1, hR1.2.2.1, hv0.2.2.2⟩
      have hNE0 : ValidRB r (nonEdgeStep db 3 0 16 B0 (R1)) (triGStep dr 128 112 R0 (triGStep dr 64 96 R0 (triGStep dr 32 80 R0 (triGStep dr 16 64 R0 (triGStep dr 8 48 R0 (triGStep dr 4 32 R0 (triGStep dr 2 16 R0 (triGStep dr 1 0 R0 (B1))))))))) :=
        nonEdgeStep_ok hNo (u := 0) (v := 1) (by decide +kernel) (⟨(hMid0).1, hv0.2.1, (hMid0).2.2.1, hv0.2.2.2⟩) hMid0
      have hNE1 : ValidRB r (nonEdgeStep db 5 0 32 B0 (nonEdgeStep db 3 0 16 B0 (R1))) (triGStep dr 128 112 R0 (triGStep dr 64 96 R0 (triGStep dr 32 80 R0 (triGStep dr 16 64 R0 (triGStep dr 8 48 R0 (triGStep dr 4 32 R0 (triGStep dr 2 16 R0 (triGStep dr 1 0 R0 (B1))))))))) :=
        nonEdgeStep_ok hNo (u := 0) (v := 2) (by decide +kernel) (⟨(hNE0).1, hv0.2.1, (hNE0).2.2.1, hv0.2.2.2⟩) hNE0
      have hNE2 : ValidRB r (nonEdgeStep db 65 0 96 B0 (nonEdgeStep db 5 0 32 B0 (nonEdgeStep db 3 0 16 B0 (R1)))) (triGStep dr 128 112 R0 (triGStep dr 64 96 R0 (triGStep dr 32 80 R0 (triGStep dr 16 64 R0 (triGStep dr 8 48 R0 (triGStep dr 4 32 R0 (triGStep dr 2 16 R0 (triGStep dr 1 0 R0 (B1))))))))) :=
        nonEdgeStep_ok hNo (u := 0) (v := 6) (by decide +kernel) (⟨(hNE1).1, hv0.2.1, (hNE1).2.2.1, hv0.2.2.2⟩) hNE1
      have hNE3 : ValidRB r (nonEdgeStep db 129 0 112 B0 (nonEdgeStep db 65 0 96 B0 (nonEdgeStep db 5 0 32 B0 (nonEdgeStep db 3 0 16 B0 (R1))))) (triGStep dr 128 112 R0 (triGStep dr 64 96 R0 (triGStep dr 32 80 R0 (triGStep dr 16 64 R0 (triGStep dr 8 48 R0 (triGStep dr 4 32 R0 (triGStep dr 2 16 R0 (triGStep dr 1 0 R0 (B1))))))))) :=
        nonEdgeStep_ok hNo (u := 0) (v := 7) (by decide +kernel) (⟨(hNE2).1, hv0.2.1, (hNE2).2.2.1, hv0.2.2.2⟩) hNE2
      have hNE4 : ValidRB r (nonEdgeStep db 6 16 32 B0 (nonEdgeStep db 129 0 112 B0 (nonEdgeStep db 65 0 96 B0 (nonEdgeStep db 5 0 32 B0 (nonEdgeStep db 3 0 16 B0 (R1)))))) (triGStep dr 128 112 R0 (triGStep dr 64 96 R0 (triGStep dr 32 80 R0 (triGStep dr 16 64 R0 (triGStep dr 8 48 R0 (triGStep dr 4 32 R0 (triGStep dr 2 16 R0 (triGStep dr 1 0 R0 (B1))))))))) :=
        nonEdgeStep_ok hNo (u := 1) (v := 2) (by decide +kernel) (⟨(hNE3).1, hv0.2.1, (hNE3).2.2.1, hv0.2.2.2⟩) hNE3
      have hNE5 : ValidRB r (nonEdgeStep db 10 16 48 B0 (nonEdgeStep db 6 16 32 B0 (nonEdgeStep db 129 0 112 B0 (nonEdgeStep db 65 0 96 B0 (nonEdgeStep db 5 0 32 B0 (nonEdgeStep db 3 0 16 B0 (R1))))))) (triGStep dr 128 112 R0 (triGStep dr 64 96 R0 (triGStep dr 32 80 R0 (triGStep dr 16 64 R0 (triGStep dr 8 48 R0 (triGStep dr 4 32 R0 (triGStep dr 2 16 R0 (triGStep dr 1 0 R0 (B1))))))))) :=
        nonEdgeStep_ok hNo (u := 1) (v := 3) (by decide +kernel) (⟨(hNE4).1, hv0.2.1, (hNE4).2.2.1, hv0.2.2.2⟩) hNE4
      have hNE6 : ValidRB r (nonEdgeStep db 130 16 112 B0 (nonEdgeStep db 10 16 48 B0 (nonEdgeStep db 6 16 32 B0 (nonEdgeStep db 129 0 112 B0 (nonEdgeStep db 65 0 96 B0 (nonEdgeStep db 5 0 32 B0 (nonEdgeStep db 3 0 16 B0 (R1)))))))) (triGStep dr 128 112 R0 (triGStep dr 64 96 R0 (triGStep dr 32 80 R0 (triGStep dr 16 64 R0 (triGStep dr 8 48 R0 (triGStep dr 4 32 R0 (triGStep dr 2 16 R0 (triGStep dr 1 0 R0 (B1))))))))) :=
        nonEdgeStep_ok hNo (u := 1) (v := 7) (by decide +kernel) (⟨(hNE5).1, hv0.2.1, (hNE5).2.2.1, hv0.2.2.2⟩) hNE5
      have hNE7 : ValidRB r (nonEdgeStep db 12 32 48 B0 (nonEdgeStep db 130 16 112 B0 (nonEdgeStep db 10 16 48 B0 (nonEdgeStep db 6 16 32 B0 (nonEdgeStep db 129 0 112 B0 (nonEdgeStep db 65 0 96 B0 (nonEdgeStep db 5 0 32 B0 (nonEdgeStep db 3 0 16 B0 (R1))))))))) (triGStep dr 128 112 R0 (triGStep dr 64 96 R0 (triGStep dr 32 80 R0 (triGStep dr 16 64 R0 (triGStep dr 8 48 R0 (triGStep dr 4 32 R0 (triGStep dr 2 16 R0 (triGStep dr 1 0 R0 (B1))))))))) :=
        nonEdgeStep_ok hNo (u := 2) (v := 3) (by decide +kernel) (⟨(hNE6).1, hv0.2.1, (hNE6).2.2.1, hv0.2.2.2⟩) hNE6
      have hNE8 : ValidRB r (nonEdgeStep db 20 32 64 B0 (nonEdgeStep db 12 32 48 B0 (nonEdgeStep db 130 16 112 B0 (nonEdgeStep db 10 16 48 B0 (nonEdgeStep db 6 16 32 B0 (nonEdgeStep db 129 0 112 B0 (nonEdgeStep db 65 0 96 B0 (nonEdgeStep db 5 0 32 B0 (nonEdgeStep db 3 0 16 B0 (R1)))))))))) (triGStep dr 128 112 R0 (triGStep dr 64 96 R0 (triGStep dr 32 80 R0 (triGStep dr 16 64 R0 (triGStep dr 8 48 R0 (triGStep dr 4 32 R0 (triGStep dr 2 16 R0 (triGStep dr 1 0 R0 (B1))))))))) :=
        nonEdgeStep_ok hNo (u := 2) (v := 4) (by decide +kernel) (⟨(hNE7).1, hv0.2.1, (hNE7).2.2.1, hv0.2.2.2⟩) hNE7
      have hNE9 : ValidRB r (nonEdgeStep db 24 48 64 B0 (nonEdgeStep db 20 32 64 B0 (nonEdgeStep db 12 32 48 B0 (nonEdgeStep db 130 16 112 B0 (nonEdgeStep db 10 16 48 B0 (nonEdgeStep db 6 16 32 B0 (nonEdgeStep db 129 0 112 B0 (nonEdgeStep db 65 0 96 B0 (nonEdgeStep db 5 0 32 B0 (nonEdgeStep db 3 0 16 B0 (R1))))))))))) (triGStep dr 128 112 R0 (triGStep dr 64 96 R0 (triGStep dr 32 80 R0 (triGStep dr 16 64 R0 (triGStep dr 8 48 R0 (triGStep dr 4 32 R0 (triGStep dr 2 16 R0 (triGStep dr 1 0 R0 (B1))))))))) :=
        nonEdgeStep_ok hNo (u := 3) (v := 4) (by decide +kernel) (⟨(hNE8).1, hv0.2.1, (hNE8).2.2.1, hv0.2.2.2⟩) hNE8
      have hNE10 : ValidRB r (nonEdgeStep db 40 48 80 B0 (nonEdgeStep db 24 48 64 B0 (nonEdgeStep db 20 32 64 B0 (nonEdgeStep db 12 32 48 B0 (nonEdgeStep db 130 16 112 B0 (nonEdgeStep db 10 16 48 B0 (nonEdgeStep db 6 16 32 B0 (nonEdgeStep db 129 0 112 B0 (nonEdgeStep db 65 0 96 B0 (nonEdgeStep db 5 0 32 B0 (nonEdgeStep db 3 0 16 B0 (R1)))))))))))) (triGStep dr 128 112 R0 (triGStep dr 64 96 R0 (triGStep dr 32 80 R0 (triGStep dr 16 64 R0 (triGStep dr 8 48 R0 (triGStep dr 4 32 R0 (triGStep dr 2 16 R0 (triGStep dr 1 0 R0 (B1))))))))) :=
        nonEdgeStep_ok hNo (u := 3) (v := 5) (by decide +kernel) (⟨(hNE9).1, hv0.2.1, (hNE9).2.2.1, hv0.2.2.2⟩) hNE9
      have hNE11 : ValidRB r (nonEdgeStep db 48 64 80 B0 (nonEdgeStep db 40 48 80 B0 (nonEdgeStep db 24 48 64 B0 (nonEdgeStep db 20 32 64 B0 (nonEdgeStep db 12 32 48 B0 (nonEdgeStep db 130 16 112 B0 (nonEdgeStep db 10 16 48 B0 (nonEdgeStep db 6 16 32 B0 (nonEdgeStep db 129 0 112 B0 (nonEdgeStep db 65 0 96 B0 (nonEdgeStep db 5 0 32 B0 (nonEdgeStep db 3 0 16 B0 (R1))))))))))))) (triGStep dr 128 112 R0 (triGStep dr 64 96 R0 (triGStep dr 32 80 R0 (triGStep dr 16 64 R0 (triGStep dr 8 48 R0 (triGStep dr 4 32 R0 (triGStep dr 2 16 R0 (triGStep dr 1 0 R0 (B1))))))))) :=
        nonEdgeStep_ok hNo (u := 4) (v := 5) (by decide +kernel) (⟨(hNE10).1, hv0.2.1, (hNE10).2.2.1, hv0.2.2.2⟩) hNE10
      have hNE12 : ValidRB r (nonEdgeStep db 80 64 96 B0 (nonEdgeStep db 48 64 80 B0 (nonEdgeStep db 40 48 80 B0 (nonEdgeStep db 24 48 64 B0 (nonEdgeStep db 20 32 64 B0 (nonEdgeStep db 12 32 48 B0 (nonEdgeStep db 130 16 112 B0 (nonEdgeStep db 10 16 48 B0 (nonEdgeStep db 6 16 32 B0 (nonEdgeStep db 129 0 112 B0 (nonEdgeStep db 65 0 96 B0 (nonEdgeStep db 5 0 32 B0 (nonEdgeStep db 3 0 16 B0 (R1)))))))))))))) (triGStep dr 128 112 R0 (triGStep dr 64 96 R0 (triGStep dr 32 80 R0 (triGStep dr 16 64 R0 (triGStep dr 8 48 R0 (triGStep dr 4 32 R0 (triGStep dr 2 16 R0 (triGStep dr 1 0 R0 (B1))))))))) :=
        nonEdgeStep_ok hNo (u := 4) (v := 6) (by decide +kernel) (⟨(hNE11).1, hv0.2.1, (hNE11).2.2.1, hv0.2.2.2⟩) hNE11
      have hNE13 : ValidRB r (nonEdgeStep db 96 80 96 B0 (nonEdgeStep db 80 64 96 B0 (nonEdgeStep db 48 64 80 B0 (nonEdgeStep db 40 48 80 B0 (nonEdgeStep db 24 48 64 B0 (nonEdgeStep db 20 32 64 B0 (nonEdgeStep db 12 32 48 B0 (nonEdgeStep db 130 16 112 B0 (nonEdgeStep db 10 16 48 B0 (nonEdgeStep db 6 16 32 B0 (nonEdgeStep db 129 0 112 B0 (nonEdgeStep db 65 0 96 B0 (nonEdgeStep db 5 0 32 B0 (nonEdgeStep db 3 0 16 B0 (R1))))))))))))))) (triGStep dr 128 112 R0 (triGStep dr 64 96 R0 (triGStep dr 32 80 R0 (triGStep dr 16 64 R0 (triGStep dr 8 48 R0 (triGStep dr 4 32 R0 (triGStep dr 2 16 R0 (triGStep dr 1 0 R0 (B1))))))))) :=
        nonEdgeStep_ok hNo (u := 5) (v := 6) (by decide +kernel) (⟨(hNE12).1, hv0.2.1, (hNE12).2.2.1, hv0.2.2.2⟩) hNE12
      have hNE14 : ValidRB r (nonEdgeStep db 160 80 112 B0 (nonEdgeStep db 96 80 96 B0 (nonEdgeStep db 80 64 96 B0 (nonEdgeStep db 48 64 80 B0 (nonEdgeStep db 40 48 80 B0 (nonEdgeStep db 24 48 64 B0 (nonEdgeStep db 20 32 64 B0 (nonEdgeStep db 12 32 48 B0 (nonEdgeStep db 130 16 112 B0 (nonEdgeStep db 10 16 48 B0 (nonEdgeStep db 6 16 32 B0 (nonEdgeStep db 129 0 112 B0 (nonEdgeStep db 65 0 96 B0 (nonEdgeStep db 5 0 32 B0 (nonEdgeStep db 3 0 16 B0 (R1)))))))))))))))) (triGStep dr 128 112 R0 (triGStep dr 64 96 R0 (triGStep dr 32 80 R0 (triGStep dr 16 64 R0 (triGStep dr 8 48 R0 (triGStep dr 4 32 R0 (triGStep dr 2 16 R0 (triGStep dr 1 0 R0 (B1))))))))) :=
        nonEdgeStep_ok hNo (u := 5) (v := 7) (by decide +kernel) (⟨(hNE13).1, hv0.2.1, (hNE13).2.2.1, hv0.2.2.2⟩) hNE13
      have hNE15 : ValidRB r (nonEdgeStep db 192 96 112 B0 (nonEdgeStep db 160 80 112 B0 (nonEdgeStep db 96 80 96 B0 (nonEdgeStep db 80 64 96 B0 (nonEdgeStep db 48 64 80 B0 (nonEdgeStep db 40 48 80 B0 (nonEdgeStep db 24 48 64 B0 (nonEdgeStep db 20 32 64 B0 (nonEdgeStep db 12 32 48 B0 (nonEdgeStep db 130 16 112 B0 (nonEdgeStep db 10 16 48 B0 (nonEdgeStep db 6 16 32 B0 (nonEdgeStep db 129 0 112 B0 (nonEdgeStep db 65 0 96 B0 (nonEdgeStep db 5 0 32 B0 (nonEdgeStep db 3 0 16 B0 (R1))))))))))))))))) (triGStep dr 128 112 R0 (triGStep dr 64 96 R0 (triGStep dr 32 80 R0 (triGStep dr 16 64 R0 (triGStep dr 8 48 R0 (triGStep dr 4 32 R0 (triGStep dr 2 16 R0 (triGStep dr 1 0 R0 (B1))))))))) :=
        nonEdgeStep_ok hNo (u := 6) (v := 7) (by decide +kernel) (⟨(hNE14).1, hv0.2.1, (hNE14).2.2.1, hv0.2.2.2⟩) hNE14
      set B2 := triGStep dr 128 112 R0 (triGStep dr 64 96 R0 (triGStep dr 32 80 R0 (triGStep dr 16 64 R0 (triGStep dr 8 48 R0 (triGStep dr 4 32 R0 (triGStep dr 2 16 R0 (triGStep dr 1 0 R0 (B1))))))))
      set R2 := nonEdgeStep db 192 96 112 B0 (nonEdgeStep db 160 80 112 B0 (nonEdgeStep db 96 80 96 B0 (nonEdgeStep db 80 64 96 B0 (nonEdgeStep db 48 64 80 B0 (nonEdgeStep db 40 48 80 B0 (nonEdgeStep db 24 48 64 B0 (nonEdgeStep db 20 32 64 B0 (nonEdgeStep db 12 32 48 B0 (nonEdgeStep db 130 16 112 B0 (nonEdgeStep db 10 16 48 B0 (nonEdgeStep db 6 16 32 B0 (nonEdgeStep db 129 0 112 B0 (nonEdgeStep db 65 0 96 B0 (nonEdgeStep db 5 0 32 B0 (nonEdgeStep db 3 0 16 B0 (R1))))))))))))))))
      have hMid : ValidRB r R2 B2 := hNE15
      cases hc1 : Nat.beq (Nat.land R2 B2) 0 with
      | false => exact validRB_conflict hMid hc1
      | true =>
        dsimp only
        set dcMid := Nat.lor dc (foldCols16 (Nat.lor (Nat.xor R2 R0) (Nat.xor B2 B0)))
        cases Nat.beq (Nat.land dcMid 254) 0 with
        | true => exact hMid
        | false =>
          dsimp only
          have hg1 := gacStep_ok (dc := dcMid) (acc := some (R2, B2)) ⟨1, by decide⟩ (by decide) hMid hv1 hMid
          have hg2 := gacStep_ok (dc := dcMid) ⟨2, by decide⟩ (by decide) hMid (hvj ⟨2, by decide⟩ (by decide) (by decide)) hg1
          have hg3 := gacStep_ok (dc := dcMid) ⟨3, by decide⟩ (by decide) hMid (hvj ⟨3, by decide⟩ (by decide) (by decide)) hg2
          have hg4 := gacStep_ok (dc := dcMid) ⟨4, by decide⟩ (by decide) hMid (hvj ⟨4, by decide⟩ (by decide) (by decide)) hg3
          have hg5 := gacStep_ok (dc := dcMid) ⟨5, by decide⟩ (by decide) hMid (hvj ⟨5, by decide⟩ (by decide) (by decide)) hg4
          have hg6 := gacStep_ok (dc := dcMid) ⟨6, by decide⟩ (by decide) hMid (hvj ⟨6, by decide⟩ (by decide) (by decide)) hg5
          have hg7 := gacStep_ok (dc := dcMid) ⟨7, by decide⟩ (by decide) hMid (hvj ⟨7, by decide⟩ (by decide) (by decide)) hg6
          dsimp only at hg7
          cases hg_eq : gacStep dcMid vj 7 R2 B2 (gacStep dcMid vj 6 R2 B2 (gacStep dcMid vj 5 R2 B2
            (gacStep dcMid vj 4 R2 B2 (gacStep dcMid vj 3 R2 B2 (gacStep dcMid vj 2 R2 B2 (gacStep dcMid v1 1 R2 B2 (some (R2, B2)))))))) with
          | none => rw [hg_eq] at hg7; exact hg7
          | some p =>
            rcases p with ⟨Rf, Bf⟩
            rw [hg_eq] at hg7; dsimp [OptValidPair] at hg7; dsimp only
            cases hc2 : Nat.beq (Nat.land Rf Bf) 0 with
            | false => exact validRB_conflict hg7 hc2
            | true => exact hg7

private lemma propPacked_ok {r : Fin 8 → Fin 16 → Bool} (hNo : ¬ HasClique r)
    {v1 vj : Nat}
    (hv1 : v1.testBit (colWord (fun i => r i 1)) = true)
    (hvj : ∀ j : Fin 16, 2 ≤ j.val → j.val ≤ 7 → vj.testBit (colWord (fun i => r i j)) = true) :
    ∀ cap dr db dc R B, ValidRB r R B → OptValid5 r (propPacked v1 vj cap dr db dc R B)
  | 0, _, _, _, _, _, hv => hv
  | cap + 1, dr, db, dc, R, B, hv => by
    unfold propPacked
    cases Nat.beq (Nat.lor dr (Nat.lor db dc)) 0 with
    | true => exact hv
    | false =>
      dsimp only
      have hs := sweepPacked_ok hNo (dr := dr) (db := db) (dc := dc) hv1 hvj hv
      cases hs_eq : sweepPacked v1 vj dr db dc R B with
      | none => rw [hs_eq] at hs; exact hs
      | some q =>
        rcases q with ⟨dr2, db2, dc2, R2, B2⟩
        rw [hs_eq] at hs; dsimp [OptValid5] at hs
        exact propPacked_ok hNo hv1 hvj cap dr2 db2 dc2 R2 B2 hs

private lemma checkPacked_ok {r : Fin 8 → Fin 16 → Bool} (hNo : ¬ HasClique r)
    {v1 vj cap : Nat}
    (hv1 : v1.testBit (colWord (fun i => r i 1)) = true)
    (hvj : ∀ j : Fin 16, 2 ≤ j.val → j.val ≤ 7 → vj.testBit (colWord (fun i => r i j)) = true) :
    ∀ depth dr db dc R B bs, ValidRB r R B → (checkPacked v1 vj cap depth dr db dc R B bs).1 = true → False
  | 0, _, _, _, _, _, _, _, h => by simp [checkPacked] at h
  | depth + 1, dr, db, dc, R, B, bs, hv, h => by
    unfold checkPacked at h
    rcases hbs : bsByte bs with ⟨tok, bs1⟩
    rw [hbs] at h
    cases tok with
    | zero =>
      dsimp only at h
      have hp := propPacked_ok hNo hv1 hvj cap dr db dc R B hv
      cases hp_eq : propPacked v1 vj cap dr db dc R B with
      | none => rw [hp_eq] at hp; exact hp
      | some _ => rw [hp_eq] at h; simp at h
    | succ v =>
      dsimp only at h
      cases hlt : decide (v < 128) with
      | false => rw [hlt] at h; simp at h
      | true =>
        rw [hlt] at h; dsimp only at h
        have hv_lt : v < 128 := of_decide_eq_true hlt
        have hp := propPacked_ok hNo hv1 hvj cap dr db dc R B hv
        cases hp_eq : propPacked v1 vj cap dr db dc R B with
        | none => rw [hp_eq] at hp; exact hp
        | some q =>
          rcases q with ⟨dr2, db2, dc2, R2, B2⟩
          rw [hp_eq] at hp h; dsimp [OptValid5] at hp; dsimp only at h
          let iv : Fin 8 := ⟨v / 16, by omega⟩
          let jv : Fin 16 := ⟨v % 16, by omega⟩
          have hvbit_lt : Nat.shiftLeft 1 v < 2 ^ 128 := by
            change 1 <<< v < 2 ^ 128
            rw [Nat.shiftLeft_eq, one_mul]
            exact Nat.pow_lt_pow_right (by decide) hv_lt
          cases hcL : checkPacked v1 vj cap depth
              (Nat.lor dr2 (Nat.shiftLeft 1 (Nat.shiftRight v 4))) db2
              (Nat.lor dc2 (Nat.land (Nat.shiftLeft 1 (Nat.land v 15)) 254))
              (Nat.lor R2 (Nat.shiftLeft 1 v)) B2 bs1 with
          | mk bL bs2 =>
            rw [hcL] at h
            cases bL with
            | false => simp at h
            | true =>
              dsimp only at h
              cases hr_iv : r iv jv with
              | true =>
                have hvR : ValidRB r (Nat.lor R2 (Nat.shiftLeft 1 v)) B2 := by
                  apply validRB_lor_R hp hvbit_lt
                  intro i0 j0 htb
                  change (1 <<< v).testBit (i0.val * 16 + j0.val) = true at htb
                  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_true_eq] at htb
                  have hi0 : i0 = iv := Fin.ext (by dsimp [iv]; have := j0.isLt; omega)
                  have hj0 : j0 = jv := Fin.ext (by dsimp [jv]; have := j0.isLt; omega)
                  rw [hi0, hj0]; exact hr_iv
                exact checkPacked_ok hNo hv1 hvj depth _ _ _ _ _ bs1 hvR (congrArg Prod.fst hcL)
              | false =>
                have hvB : ValidRB r R2 (Nat.lor B2 (Nat.shiftLeft 1 v)) := by
                  apply validRB_lor_B hp hvbit_lt
                  intro i0 j0 htb
                  change (1 <<< v).testBit (i0.val * 16 + j0.val) = true at htb
                  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_true_eq] at htb
                  have hi0 : i0 = iv := Fin.ext (by dsimp [iv]; have := j0.isLt; omega)
                  have hj0 : j0 = jv := Fin.ext (by dsimp [jv]; have := j0.isLt; omega)
                  rw [hi0, hj0]; exact hr_iv
                exact checkPacked_ok hNo hv1 hvj depth _ _ _ _ _ bs2 hvB h

-- ============================================================================
-- Symmetry & H2 Bridge
-- ============================================================================

private def getAt (p : List Nat) (i : Nat) : Nat := p.getD i 0

private def checkAuto (n mask : Nat) (p : List Nat) : Bool :=
  (List.range n).all fun i =>
    decide (getAt p i < n) &&
    (List.range n).all fun j =>
      if i == j then true
      else (getAt p i != getAt p j) && (symEdge mask (getAt p i) (getAt p j) == symEdge mask i j)

private lemma checkAuto_lt {n mask : Nat} {p : List Nat} (hc : checkAuto n mask p = true)
    {i : Nat} (hi : i < n) : getAt p i < n := by
  have h1 := List.all_eq_true.mp hc i (List.mem_range.mpr hi)
  rw [Bool.and_eq_true] at h1
  exact of_decide_eq_true h1.1

private lemma checkAuto_isAuto {n mask : Nat} {p : List Nat} (hc : checkAuto n mask p = true) :
    IsAuto n mask (fun i => ⟨getAt p i.val, checkAuto_lt hc i.isLt⟩) := by
  have hpair : ∀ i j : Fin n, i ≠ j →
      getAt p i.val ≠ getAt p j.val ∧
      symEdge mask (getAt p i.val) (getAt p j.val) = symEdge mask i.val j.val := by
    intro i j hij
    have h1 := List.all_eq_true.mp hc i.val (List.mem_range.mpr i.isLt)
    rw [Bool.and_eq_true] at h1
    have h2 := List.all_eq_true.mp h1.2 j.val (List.mem_range.mpr j.isLt)
    have hne : (i.val == j.val) = false := beq_false_of_ne (fun h => hij (Fin.ext h))
    rw [hne] at h2
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at h2
    exact h2
  refine ⟨fun i j hij => ?_, fun i j hij => (hpair i j hij).2⟩
  by_contra hne
  exact (hpair i j hne).1 (congrArg Fin.val hij)

private lemma isAuto_id (n mask : Nat) : IsAuto n mask id :=
  ⟨Function.injective_id, fun _ _ _ => rfl⟩

private def rotations (k i : Fin 8) : Fin 8 := i + k
private def reflections (k i : Fin 8) : Fin 8 := k - i

private lemma dihedral_auto : ∀ k : Fin 8,
    IsAuto 8 g8Mask (rotations k) ∧ IsAuto 8 g8Mask (reflections k) := by
  unfold IsAuto Function.Injective
  decide +kernel

private def rAut1 : List Nat := [1, 5, 0, 7, 2, 6, 3, 4, 14, 15, 11, 8, 13, 10, 9, 12]
private def rAut2 : List Nat := [2, 0, 4, 6, 7, 1, 5, 3, 11, 14, 13, 10, 15, 12, 8, 9]
private def rAut3 : List Nat := [3, 7, 6, 0, 5, 4, 2, 1, 12, 10, 9, 15, 8, 14, 13, 11]
private def rAut4 : List Nat := [4, 2, 7, 5, 3, 0, 1, 6, 10, 8, 12, 13, 9, 15, 11, 14]
private def rAut5 : List Nat := [5, 6, 1, 4, 0, 3, 7, 2, 9, 12, 8, 14, 10, 11, 15, 13]
private def rAut6 : List Nat := [6, 3, 5, 2, 1, 7, 4, 0, 15, 13, 14, 9, 11, 8, 12, 10]
private def rAut7 : List Nat := [7, 4, 3, 1, 6, 2, 0, 5, 13, 11, 15, 12, 14, 9, 10, 8]

private lemma rAut1_ok : checkAuto 16 g16Mask rAut1 = true := by decide +kernel
private lemma rAut2_ok : checkAuto 16 g16Mask rAut2 = true := by decide +kernel
private lemma rAut3_ok : checkAuto 16 g16Mask rAut3 = true := by decide +kernel
private lemma rAut4_ok : checkAuto 16 g16Mask rAut4 = true := by decide +kernel
private lemma rAut5_ok : checkAuto 16 g16Mask rAut5 = true := by decide +kernel
private lemma rAut6_ok : checkAuto 16 g16Mask rAut6 = true := by decide +kernel
private lemma rAut7_ok : checkAuto 16 g16Mask rAut7 = true := by decide +kernel

private lemma right_aut_col0 (j : Fin 16) (hj1 : 1 ≤ j.val) (hj7 : j.val ≤ 7) :
    ∃ q : Fin 16 → Fin 16, IsAuto 16 g16Mask q ∧ q 0 = j := by
  rcases j with ⟨jv, hjv⟩
  dsimp only at hj1 hj7
  interval_cases jv
  · exact ⟨_, checkAuto_isAuto rAut1_ok, rfl⟩
  · exact ⟨_, checkAuto_isAuto rAut2_ok, rfl⟩
  · exact ⟨_, checkAuto_isAuto rAut3_ok, rfl⟩
  · exact ⟨_, checkAuto_isAuto rAut4_ok, rfl⟩
  · exact ⟨_, checkAuto_isAuto rAut5_ok, rfl⟩
  · exact ⟨_, checkAuto_isAuto rAut6_ok, rfl⟩
  · exact ⟨_, checkAuto_isAuto rAut7_ok, rfl⟩

private def extRows (r : Fin 8 → Fin 16 → Bool) (i j : Nat) : Bool :=
  if h : i < 8 ∧ j < 16 then r ⟨i, h.1⟩ ⟨j, h.2⟩ else false

private def allCols : List (Nat × Nat) :=
  (List.range 16).flatMap fun j => (List.range 8).map fun i => (i, j)

private def col1List : List (Nat × Nat) := (List.range 8).map fun i => (i, 1)
private def rest15 : List (Nat × Nat) := ((List.range 16).drop 1).flatMap fun j => (List.range 8).map fun i => (i, j)
private def rest14 : List (Nat × Nat) := ((List.range 16).drop 2).flatMap fun j => (List.range 8).map fun i => (i, j)

private lemma lexCol_lt (f : Nat → Nat → Bool) : ∀ L : List (Nat × Nat), lexCol L f < 2 ^ L.length
  | [] => by simp [lexCol]
  | (i, j) :: t => by
    have ih := lexCol_lt f t
    simp only [lexCol, List.length_cons, pow_succ']
    split <;> omega

private lemma lexCol_append (f : Nat → Nat → Bool) :
    ∀ L1 L2 : List (Nat × Nat), lexCol (L1 ++ L2) f = lexCol L1 f * 2 ^ L2.length + lexCol L2 f
  | [], L2 => by simp [lexCol]
  | (i, j) :: t, L2 => by
    simp only [List.cons_append, lexCol, List.length_append, pow_add, lexCol_append f t L2]
    split <;> ring

private lemma lexCol_col_eq (r : Fin 8 → Fin 16 → Bool) (c : Fin 16) :
    lexCol ((List.range 8).map fun i => (i, c.val)) (extRows r) = colWord (fun i => r i c) := by
  unfold colWord col0List
  have haux : ∀ L : List Nat, (∀ i ∈ L, i < 8) →
      lexCol (L.map fun i => (i, c.val)) (extRows r) =
      lexCol (L.map fun i => (i, 0)) (fun i _ => r (Fin.ofNat 8 i) c) := by
    intro L
    induction L with
    | nil => intro _; rfl
    | cons a t ih =>
      intro hall
      have ha : a < 8 := hall a List.mem_cons_self
      have ht : ∀ i ∈ t, i < 8 := fun i hi => hall i (List.mem_cons_of_mem _ hi)
      simp only [List.map_cons, lexCol, List.length_map, ih ht]
      have hcond : a < 8 ∧ c.val < 16 := ⟨ha, c.isLt⟩
      have hfin : (⟨a, ha⟩ : Fin 8) = Fin.ofNat 8 a := Fin.ext (Nat.mod_eq_of_lt ha).symm
      unfold extRows
      simp only [dif_pos hcond, hfin]
  exact haux (List.range 8) (fun _ hi => List.mem_range.mp hi)

private lemma col0_mono {r1 r2 : Fin 8 → Fin 16 → Bool}
    (h : lexCol allCols (extRows r1) ≤ lexCol allCols (extRows r2)) :
    colWord (fun i => r1 i 0) ≤ colWord (fun i => r2 i 0) := by
  change lexCol (col0List ++ rest15) (extRows r1) ≤ lexCol (col0List ++ rest15) (extRows r2) at h
  have hlen : rest15.length = 120 := by decide +kernel
  rw [lexCol_append, lexCol_append, hlen] at h
  have hc1 : lexCol col0List (extRows r1) = colWord (fun i => r1 i 0) := lexCol_col_eq r1 0
  have hc2 : lexCol col0List (extRows r2) = colWord (fun i => r2 i 0) := lexCol_col_eq r2 0
  rw [hc1, hc2] at h
  have hlt := lexCol_lt (extRows r2) rest15
  rw [hlen] at hlt
  omega

private lemma col1_mono {r1 r2 : Fin 8 → Fin 16 → Bool}
    (h : lexCol allCols (extRows r1) ≤ lexCol allCols (extRows r2))
    (h0 : colWord (fun i => r1 i 0) = colWord (fun i => r2 i 0)) :
    colWord (fun i => r1 i 1) ≤ colWord (fun i => r2 i 1) := by
  change lexCol (col0List ++ (col1List ++ rest14)) (extRows r1) ≤
         lexCol (col0List ++ (col1List ++ rest14)) (extRows r2) at h
  have hlen14 : rest14.length = 112 := by decide +kernel
  have hlen15 : (col1List ++ rest14).length = 120 := by decide +kernel
  rw [lexCol_append (L1 := col0List), lexCol_append (L1 := col0List), hlen15,
      lexCol_append (L1 := col1List), lexCol_append (L1 := col1List), hlen14] at h
  have hc10 : lexCol col0List (extRows r1) = colWord (fun i => r1 i 0) := lexCol_col_eq r1 0
  have hc20 : lexCol col0List (extRows r2) = colWord (fun i => r2 i 0) := lexCol_col_eq r2 0
  have hc11 : lexCol col1List (extRows r1) = colWord (fun i => r1 i 1) := lexCol_col_eq r1 1
  have hc21 : lexCol col1List (extRows r2) = colWord (fun i => r2 i 1) := lexCol_col_eq r2 1
  rw [hc10, hc20, hc11, hc21, h0] at h
  have hlt := lexCol_lt (extRows r2) rest14
  rw [hlen14] at hlt
  omega

private def rotWord (k : Fin 8) (w : Nat) : Nat :=
  colWord (fun i => w.testBit (7 - (rotations k i).val))

private def reflWord (k : Fin 8) (w : Nat) : Nat :=
  colWord (fun i => w.testBit (7 - (reflections k i).val))

private lemma colWord_rot (c : Fin 8 → Bool) (k : Fin 8) :
    colWord (fun i => c (rotations k i)) = rotWord k (colWord c) := by
  unfold rotWord; congr 1; funext i; exact (colWord_testBit c (rotations k i)).symm

private lemma colWord_refl (c : Fin 8 → Bool) (k : Fin 8) :
    colWord (fun i => c (reflections k i)) = reflWord k (colWord c) := by
  unfold reflWord; congr 1; funext i; exact (colWord_testBit c (reflections k i)).symm

private def checkColMeta (col0 v1 vj initR initB : Nat) : Bool :=
  decide (initR < 2 ^ 128) && decide (initB < 2 ^ 128) &&
  ((List.range 8).all fun i => (List.range 16).all fun j =>
    (!initR.testBit (i * 16 + j) || ((j == 0) && col0.testBit (7 - i))) &&
    (!initB.testBit (i * 16 + j) || ((j == 0) && !col0.testBit (7 - i)))) &&
  ((List.range 256).all fun w =>
    let okJ := (List.range 8).all fun k =>
      decide (rotWord (Fin.ofNat 8 k) w ≤ col0) && decide (reflWord (Fin.ofNat 8 k) w ≤ col0)
    let ok1 := okJ && (List.range 8).all fun k =>
      (!(rotWord (Fin.ofNat 8 k) col0 == col0) || decide (rotWord (Fin.ofNat 8 k) w ≤ w)) &&
      (!(reflWord (Fin.ofNat 8 k) col0 == col0) || decide (reflWord (Fin.ofNat 8 k) w ≤ w))
    (!okJ || vj.testBit w) && (!ok1 || v1.testBit w))

private structure NodeRefuted (v1 vj R B : Nat) : Prop where
  run : ∀ {r : Fin 8 → Fin 16 → Bool}, ¬ HasClique r →
    v1.testBit (colWord (fun i => r i 1)) = true →
    (∀ j : Fin 16, 2 ≤ j.val → j.val ≤ 7 → vj.testBit (colWord (fun i => r i j)) = true) →
    ValidRB r R B → False

private lemma leafNode_ok {v1 vj cap dr db dc R B : Nat} {cert : List Nat}
    (hc : (checkPacked v1 vj cap 128 dr db dc R B (.mk 0 0 cert)).1 = true) :
    NodeRefuted v1 vj R B :=
  ⟨fun hNo hv1 hvj hv => checkPacked_ok hNo hv1 hvj 128 dr db dc R B (.mk 0 0 cert) hv hc⟩

private lemma branchNode_ok {v1 vj R B R1 B1 : Nat} (iv : Fin 8) (jv : Fin 16)
    (hR1 : R1 = Nat.lor R (Nat.shiftLeft 1 (iv.val * 16 + jv.val)))
    (hB1 : B1 = Nat.lor B (Nat.shiftLeft 1 (iv.val * 16 + jv.val)))
    (hT : NodeRefuted v1 vj R1 B)
    (hF : NodeRefuted v1 vj R B1) :
    NodeRefuted v1 vj R B := ⟨by
  intro r hNo hv1 hvj hv
  have hlt : Nat.shiftLeft 1 (iv.val * 16 + jv.val) < 2 ^ 128 := by
    change 1 <<< (iv.val * 16 + jv.val) < 2 ^ 128
    rw [Nat.shiftLeft_eq, one_mul]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  cases hr : r iv jv with
  | true =>
    apply hT.run hNo hv1 hvj
    rw [hR1]
    apply validRB_lor_R hv hlt
    intro i0 j0 htb
    change (1 <<< (iv.val * 16 + jv.val)).testBit (i0.val * 16 + j0.val) = true at htb
    rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_true_eq] at htb
    have hi0 : i0 = iv := Fin.ext (by have := j0.isLt; omega)
    have hj0 : j0 = jv := Fin.ext (by have := j0.isLt; omega)
    rw [hi0, hj0]; exact hr
  | false =>
    apply hF.run hNo hv1 hvj
    rw [hB1]
    apply validRB_lor_B hv hlt
    intro i0 j0 htb
    change (1 <<< (iv.val * 16 + jv.val)).testBit (i0.val * 16 + j0.val) = true at htb
    rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_true_eq] at htb
    have hi0 : i0 = iv := Fin.ext (by have := j0.isLt; omega)
    have hj0 : j0 = jv := Fin.ext (by have := j0.isLt; omega)
    rw [hi0, hj0]; exact hr⟩

private lemma refute_col {col0 v1 vj initR initB : Nat}
    (hmeta : checkColMeta col0 v1 vj initR initB = true)
    (href : NodeRefuted v1 vj initR initB)
    (r : Fin 8 → Fin 16 → Bool)
    (hmax : ∀ p q, IsAuto 8 g8Mask p → IsAuto 16 g16Mask q →
      lexCol allCols (extRows (fun i j => r (p i) (q j))) ≤ lexCol allCols (extRows r))
    (hcol0 : colWord (fun i => r i 0) = col0) :
    HasClique r := by
  by_contra hNo
  unfold checkColMeta at hmeta
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hmeta
  rcases hmeta with ⟨⟨⟨hR_lt, hB_lt⟩, hinit⟩, hmasks⟩
  have hv0 : ValidRB r initR initB := by
    refine ⟨hR_lt, hB_lt, ?_, ?_⟩
    · intro i j hij
      have h1 := List.all_eq_true.mp (List.all_eq_true.mp hinit i.val (List.mem_range.mpr i.isLt)) j.val (List.mem_range.mpr j.isLt)
      rw [Bool.and_eq_true] at h1
      have hr1 := h1.1
      rw [hij] at hr1
      simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hr1
      have hj0 : j = 0 := Fin.ext hr1.1
      subst hj0
      rw [← colWord_testBit (fun k => r k 0) i, hcol0]
      exact hr1.2
    · intro i j hij
      have h1 := List.all_eq_true.mp (List.all_eq_true.mp hinit i.val (List.mem_range.mpr i.isLt)) j.val (List.mem_range.mpr j.isLt)
      rw [Bool.and_eq_true] at h1
      have hb1 := h1.2
      rw [hij] at hb1
      simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hb1
      have hj0 : j = 0 := Fin.ext hb1.1
      subst hj0
      rw [← colWord_testBit (fun k => r k 0) i, hcol0]
      exact hb1.2
  have hj_bound : ∀ (j : Fin 16), 1 ≤ j.val → j.val ≤ 7 →
      (List.range 8).all (fun k =>
        decide (rotWord (Fin.ofNat 8 k) (colWord (fun i => r i j)) ≤ col0) &&
        decide (reflWord (Fin.ofNat 8 k) (colWord (fun i => r i j)) ≤ col0)) = true := by
    intro j hj1 hj7
    obtain ⟨q, hq, hq0⟩ := right_aut_col0 j hj1 hj7
    rw [List.all_eq_true]
    intro k hk
    let kf : Fin 8 := Fin.ofNat 8 k
    have hrot := col0_mono (hmax (rotations kf) q (dihedral_auto kf).1 hq)
    have hrefl := col0_mono (hmax (reflections kf) q (dihedral_auto kf).2 hq)
    rw [hq0, colWord_rot (fun i => r i j) kf, hcol0] at hrot
    rw [hq0, colWord_refl (fun i => r i j) kf, hcol0] at hrefl
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hrot, hrefl⟩
  have hvj : ∀ j : Fin 16, 2 ≤ j.val → j.val ≤ 7 → vj.testBit (colWord (fun i => r i j)) = true := by
    intro j hj2 hj7
    have hm := List.all_eq_true.mp hmasks (colWord (fun i => r i j)) (List.mem_range.mpr (colWord_lt _))
    rw [Bool.and_eq_true] at hm
    have hm1 := hm.1
    rw [hj_bound j (by omega) hj7] at hm1
    simpa using hm1
  have hv1 : v1.testBit (colWord (fun i => r i 1)) = true := by
    have hm := List.all_eq_true.mp hmasks (colWord (fun i => r i 1)) (List.mem_range.mpr (colWord_lt _))
    rw [Bool.and_eq_true] at hm
    have hm2 := hm.2
    have hok1 : ((List.range 8).all (fun k =>
        decide (rotWord (Fin.ofNat 8 k) (colWord (fun i => r i 1)) ≤ col0) &&
        decide (reflWord (Fin.ofNat 8 k) (colWord (fun i => r i 1)) ≤ col0)) &&
      (List.range 8).all (fun k =>
        (!(rotWord (Fin.ofNat 8 k) col0 == col0) || decide (rotWord (Fin.ofNat 8 k) (colWord (fun i => r i 1)) ≤ colWord (fun i => r i 1))) &&
        (!(reflWord (Fin.ofNat 8 k) col0 == col0) || decide (reflWord (Fin.ofNat 8 k) (colWord (fun i => r i 1)) ≤ colWord (fun i => r i 1))))) = true := by
      rw [Bool.and_eq_true]
      refine ⟨hj_bound 1 (by decide) (by decide), ?_⟩
      rw [List.all_eq_true]
      intro k _
      let kf : Fin 8 := Fin.ofNat 8 k
      rw [Bool.and_eq_true]
      constructor
      · cases heq : (rotWord kf col0 == col0)
        · simp
        · simp only [Bool.not_true, Bool.false_or, decide_eq_true_eq]
          have h0eq : colWord (fun i => r (rotations kf i) ((id : Fin 16 → Fin 16) 0)) = colWord (fun i => r i 0) := by
            change colWord (fun i => r (rotations kf i) 0) = _
            rw [colWord_rot (fun i => r i 0) kf, hcol0]; exact beq_iff_eq.mp heq
          have h1m := col1_mono (hmax (rotations kf) id (dihedral_auto kf).1 (isAuto_id 16 g16Mask)) h0eq
          change colWord (fun i => r (rotations kf i) 1) ≤ _ at h1m
          rwa [colWord_rot (fun i => r i 1) kf] at h1m
      · cases heq : (reflWord kf col0 == col0)
        · simp
        · simp only [Bool.not_true, Bool.false_or, decide_eq_true_eq]
          have h0eq : colWord (fun i => r (reflections kf i) ((id : Fin 16 → Fin 16) 0)) = colWord (fun i => r i 0) := by
            change colWord (fun i => r (reflections kf i) 0) = _
            rw [colWord_refl (fun i => r i 0) kf, hcol0]; exact beq_iff_eq.mp heq
          have h1m := col1_mono (hmax (reflections kf) id (dihedral_auto kf).2 (isAuto_id 16 g16Mask)) h0eq
          change colWord (fun i => r (reflections kf i) 1) ≤ _ at h1m
          rwa [colWord_refl (fun i => r i 1) kf] at h1m
    rw [hok1] at hm2
    simpa using hm2
  exact href.run hNo hv1 hvj hv0

private lemma h1_lex_eq (f : Nat → Nat → Bool) :
    ∀ L : List (Nat × Nat),
      OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H4_R1_H3_R2.H1.lex f L = lexCol L f
  | [] => rfl
  | (i, j) :: t => by
    simp only [OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H4_R1_H3_R2.H1.lex, lexCol, h1_lex_eq f t]

private def V1_164 : Nat := 0x110015011500000000000505110000000000170511
private def VJ_164 : Nat := 0x110015011500000000000507170000033700170737
private def IR_164 : Nat := 0x100000000000100000001
private def IB_164 : Nat := 0x10001000000010001000000010000
private theorem meta_164 : checkColMeta 164 V1_164 VJ_164 IR_164 IB_164 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_164_0 : (checkPacked V1_164 VJ_164 8 128 255 255 254 0x100000000000300000001 0x10001000000010001000000010000 (.mk 0 0 [0x3515030023004500530013000800250005001700540014])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_164_1 : (checkPacked V1_164 VJ_164 8 128 255 255 254 0x300000000000100000001 0x10001000000010001000200010000 (.mk 0 0 [0x2300000004003312002307000023150000070023000600640075240300540053, 0x1500053264004443130033736a2b000000000063330004120027003505007500, 0x4400450513630075003539000012462c000000630043125a0000000000000000, 0x231200130044730033006500770055000500170400000000000000003312, 0x6300750035390000124600000000004373120027050007001500000675230000, 0x33124400450513])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_164_2 : (checkPacked V1_164 VJ_164 8 128 255 255 254 0x100000000000100000001 0x10001000200010001000200010000 (.mk 0 0 [0x640013420032140000000032136200720c000000320033620072090000135453, 0x50472000000000000006232130036240034020073060065007218000000, 0x64620413750005007400060034320033020000000032130002622a0000026500, 0x13621200000004001500056400440000000000000045003524001500, 0x75005500350073003372000032150000000062006332140015007600161354, 0x253214050074730063001662003512002700760c7a0000000025000323050007, 0x1200025900000000034200320208000000140042120002160000000000000000, 0x234000000006212000203760000002300030227000000000000056300321462, 0x68000000000062001463003200230300731200027e00000032000223280000, 0x4372000000420032020000000000023200260033004678005614000900740020, 0x6050045001534040009006600146300000000003616000625004500350574, 0x5500346800780046000003580069004e6a0067000000000000460036160026, 0x744800380066000003580049006e4a0047000000000000140300040023450035, 0x46000500242300130600330002657300000000001403001300040015004500, 0x2740000000000040023120013050002007900780027627e00000000000756, 0x6643003300445069005755000000000007005556004600050024230013060033, 0x2314000402006232003300420000000000000000621200024200323467004600, 0x4300237762000000000200043300230013003600643257000000000000341300, 0x13020004640024070046001506007600080070000000003212040002005800, 0x32030013027d0000326f0057006e63000000004362320c5a0000000000000023, 0xb00070f006800650000000342003200625b00806c00000000000044144200, 0x420032130200230003650000000302000000000000000003620200424f7b0023, 0x4300333200230302001200070057000662000c005b0056000500000000, 0x0])).1 = true := by decide +kernel
private theorem cert_164 : NodeRefuted V1_164 VJ_164 IR_164 IB_164 :=
  (branchNode_ok (R := IR_164) (B := IB_164) (R1 := 0x100000000000300000001) (B1 := 0x10001000000010001000200010000) ⟨2, by decide⟩ ⟨1, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_164_0) (branchNode_ok (R := 0x100000000000100000001) (B := 0x10001000000010001000200010000) (R1 := 0x300000000000100000001) (B1 := 0x10001000200010001000200010000) ⟨5, by decide⟩ ⟨1, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_164_1) (leafNode_ok raw_164_2)))

private def V1_168 : Nat := 0x1150015051500000000001500370000003500000035
private def VJ_168 : Nat := 0x1150015051500000000001707370000073700370737
private def IR_168 : Nat := 0x10000000100000001
private def IB_168 : Nat := 0x10001000100000001000000010000
private theorem meta_168 : checkColMeta 168 V1_168 VJ_168 IR_168 IB_168 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_168_0 : (checkPacked V1_168 VJ_168 8 128 255 255 254 0x30000000100000001 0x10001000100000001000000010000 (.mk 0 0 [0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_168_1 : (checkPacked V1_168 VJ_168 8 128 255 255 254 0x10000000100000005 0x10001000100020001000000010000 (.mk 0 0 [0x330035001517001600000000000000001500055432060016450035630053332c, 0x1228000000140004002300320022020012080000000000007252220012003214, 0x122400000012230022000204004a000000000534002432290000220023003200, 0x12002300350015000000000035150072000574006400442200])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_168_2 : (checkPacked V1_168 VJ_168 8 128 255 255 254 0x10000000100000001 0x10001000100020001000000010004 (.mk 0 0 [0x25007300151300160006320035331a004300072400230027001800052904, 0x1533320043240073001e004c00270007000600180005132c0000000000, 0x730033130062220800170005020000000835004500370025001700124a000000, 0x46066554536200523432002200431523003300240000000000246300, 0x5200630016003500131500050043002700070025002324000022000000000000, 0x1218000000000000630053523300053413002335000012364900000000655300, 0x1210000000230013220012270048000600000000000000452572520015432200, 0x5640054536206320035341200000000321200452500150023000013070000, 0x52003313003600005228000800164400342b000000000000000000250015, 0x7300630074435200331513000607000500170025002344002a020000, 0x2200000000000000006352005505740015540036003313350025002349000000, 0x3206000000143200250015184a00000000003315130006070005001700250023, 0x5300643200150027000700261333000000000015000563005233130026005300, 0x15746200526354003600264313323500000000000000000045250574546300, 0x1423001332004300151b0000130032270000000000000000000016005505, 0x640054007353620052006300553425140015002432000000, 0x1200250000000000250514122a000012443b000a004800280037003643002c, 0x5223001300280008001700150036001614003e3a220029440000000000055422, 0x25740064051462005253321200360007002600150000720000000000005372, 0x5305240014331300230000050a22000000000000000000000635, 0x3400240014630053007362005232120700350000522700005215230013, 0x14636200533212000000])).1 = true := by decide +kernel
private theorem cert_168 : NodeRefuted V1_168 VJ_168 IR_168 IB_168 :=
  (branchNode_ok (R := IR_168) (B := IB_168) (R1 := 0x30000000100000001) (B1 := 0x10001000100020001000000010000) ⟨4, by decide⟩ ⟨1, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_168_0) (branchNode_ok (R := 0x10000000100000001) (B := 0x10001000100020001000000010000) (R1 := 0x10000000100000005) (B1 := 0x10001000100020001000000010004) ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_168_1) (leafNode_ok raw_168_2)))

private def V1_200 : Nat := 0x111000005150117171700000015003717770007077f033f177f
private def VJ_200 : Nat := 0x111000005150117171700000015003717770007077f033f177f
private def IR_200 : Nat := 0x10000000000010001
private def IB_200 : Nat := 0x10001000100000001000100000000
private theorem meta_200 : checkColMeta 200 V1_200 VJ_200 IR_200 IB_200 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_200_0 : (checkPacked V1_200 VJ_200 8 128 255 255 254 0x1010000000008010801 0x10001000100000001000100000000 (.mk 0 0 [0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_200_1 : (checkPacked V1_200 VJ_200 8 128 255 255 254 0x1090000000000010801 0x10001000100000001000108000000 (.mk 0 0 [0x16523225001555740065051200807263340f0000000025001505003200221254, 0x1700154000000000006300535222123639000000000000000000000000360006, 0x805000000000000000000023120065053574520064005300626372007a006900, 0x62320012000000000000527200623223120022300000000012726300643500, 0x6700473700275b075f005c0000123e000012000000220023263c003e00000072, 0x3d004800150000000000003274001272630064240016000000000032220012, 0x733400000000126200320063520000000000000073006362120032220023794d, 0x6669740080500000000000000000005232120025001523720500620026697400, 0x120033530052220023007246004524003262006b0016005f00596000797600, 0x6300335300620052003200232722002a2416720000000000000000000063, 0x25001505226400530052622400000022002362005200120063003200000000, 0x241200720077767800480066001500800008007d6369740000000000000035, 0x57352332200230032005524001253000000000000000552320022, 0x6224000000005212002200156400630032000000220027003624167200000000, 0x350025001505226400530052])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_200_2 : (checkPacked V1_200 VJ_200 8 128 255 255 254 0x1010000000004010801 0x10001000100080001000108000000 (.mk 0 0 [0x7800000000003200227243520012006206160017000000002362127679541a0d, 0x320033237200120000000000003200330022720052001262006500256323, 0x2352003222001262004300000000005300430052126500456200720000, 0x520006007573567a0076792800000000003500250062121500052400323d0000, 0x452300242a002629000000000000000000002400720022001262324300332300, 0x33006200522f2300000000000000000032002212520064003373001500532500, 0x34007232002443005300330022006200520076007573001679280000, 0x2200770066167300000000000034430033220024006200630053003236730000, 0x62006d1a00161800000000235222003238080000000000320043720062005200, 0x6300330062520054340053232200240075363900000000001200730033630052, 0x221200230052280046003f00000000620063003373231656000000000000, 0x2200244300326200630033732300526d000000321200220000120000, 0x757300740000000000000063620022120072330043003200262a235d1a0000, 0x22006400457352005300430000000000235200320022005300437773620000, 0x2372])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_200_3 : (checkPacked V1_200 VJ_200 8 128 255 255 254 0x1110000000000010801 0x1000100010008000100010c000000 (.mk 0 0 [0x5200532312727e000000000053230072620052327b00000013123d0039004335, 0x533200222300521362127800005300123300000000000000002400140463, 0x7f000000000000000400132362120057530052567d00000022120d0000000000, 0x2313720073630062660032365d00595500000000620052120032220023001400, 0x12001322002300376e003a3e530000000000000000001400043322001200, 0x77680000000000003222001200040034626d003a3d0060580000121808000000, 0x5f5213000000003200220012001300330052620064630080007c000000620064, 0x3400147200042463230033320022003a3d58000000230032002236, 0x2600000000633322002300720062000000332200230072006200326848000000, 0x6222001234233200245b00000000003200222337001424007300, 0x150000000000007200226300044352003300620032002f005823140000270017, 0x520012230032220000003200220033122400000000520032001264005400666a, 0x43520032575e63006e0000000000720012760006005256736d00696500000000, 0x22001400360015720052001200730033000000000000041322001200233300, 0x2300221300126200725200325d005a0059000656001464005c00000000001332, 0x5332003322001200230052630006001756002516727e00430000000000000000, 0x723200330052370017000653005956005c00257b000000000000000000140004, 0x2312130072006200326052005a57000000000000000014000463220012002300, 0x13230062220024003800670037630056540053000000002200, 0x530033620052006a32003a0027])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_200_4 : (checkPacked V1_200 VJ_200 8 128 255 255 254 0x1010000000000010881 0x1000100010018000100010c000000 (.mk 0 0 [0x22000000000000237200226313006200000023130032767d4e12550020005d18, 0x1263620064000000000000004332003323001363006272220000000023623200, 0x4001462001200637372007a7d003800286055005d5800000000005222003200, 0x7900380000000000220075007400657d62006a6d000000000000000013320022, 0x52007f7d006b002865620070006d006c680000000000135200326200647000, 0x38002800000000000000000054342200247300632300320033124300130053, 0x567572000555004300000000000022001200235313003332003437, 0x13620012006300520066736d1d007b750000000000531322004300526280007c, 0x62005200120004720073006e004700071e130000000000000000140004003322, 0x2322000000006322002362005300521f12000000000000000024143300232253, 0x5200537200622423000000000000002400143300047353620052006329002600, 0x2600252b000032177200003230220000000000000000003432640014000463, 0x3200126200630033005422002473231a00007200003200000000243300230032, 0x24000400336200520063005373233622002e00262a000000000000, 0x63006243003300520000])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_200_5 : (checkPacked V1_200 VJ_200 8 128 255 255 254 0x1010000000000010801 0x1000100010018000100010c000080 (.mk 0 0 [0x637252002200537e7a32000000000000635200537200622500043200222f2313, 0x222e000000000053120022620052002400045d0066005c002600727600000000, 0x22001250000022001240000000720062220012005300523c0000000000046253, 0x5348002256000012360040000052002600360000000000530036002662006454, 0x52040014007472001222002a00282d002e00000000006300125200, 0x384000000000630072006200562500042426002d2800302200000052002212, 0x3400740072005800000000006300622400045300723200120033005225290039, 0x6233245300000000000014000473625332001200000053006232001200, 0x3c002e0000000000000063003372006200140004533200120035243600160000, 0x336358000000520022007700070075005373681400000000123400543d000400, 0x2400040072322300220016525700050026730053004329630000004300, 0x6665741a0000000022001200337300532300365d0000123d0d000000000000, 0x2300528016001700000023127679000000000000005212002232550600050068, 0x5256120072000000322200120064006200000000623222001266000000330062, 0x2e002d2a000000000053004332002200332300620052120000000062006300, 0x436e630000002300280053556d1a000000000000003400634352222300240033, 0x24005300335a0000125800000000000000620032002212750005557300535200, 0x54230000002272000023003273000000000000520032001262006434222300, 0x62005243230033223e002e73002d00262a000000005200322200120058, 0x634300330062005200000000])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_200_6 : (checkPacked V1_200 VJ_200 8 128 255 255 254 0x1090000000000010001 0x10001000100000001000100000800 (.mk 0 0 [0x33002362005200322200027d74530f0000000000002515000552220254, 0x720062322200330055000200666a00262978000022801d0000321f00, 0x22003224000270000000000000242362005202007232003300550000, 0x6200000000000532722306220026340000006422000200320034006200520006, 0x240000022c004800302233000000620052320000000005002372320002003300, 0x4700000000150072740064001600450200050000000000000226003639280047, 0x17002622730000000000637200022352002200620064007600660006004800, 0x162400060500756200656400450025003600343a00595a004815003533003229, 0x697400640052007c005f20001700760080720000000000000000000000000046, 0x20000000000000000002500051534002400533223020062])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_200_7 : (checkPacked V1_200 VJ_200 8 128 255 255 254 0x1010000000002410001 0x10001000100080001000100000800 (.mk 0 0 [0x13620012000252003235220000000000322200120052000262640063450607, 0x22403130000000000220300232b2c0000520000000000007400430064000323, 0x12000d7c00576700000026004562000000000000003500251554536222001200, 0x6200326356000200666057000000000000730200720032220023005553005200, 0x736c007a000000002300226200320002006e005c00686c0000000000230022, 0x22000212330003003600000000230200031229267400000022001200020008, 0x62552c00005200000000000024645200544500252b00276a0212797600000000, 0x6200030072005200221226000023000306000000000000236200320022520000, 0x22300])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_200_8 : (checkPacked V1_200 VJ_200 8 128 255 255 254 0x1010000000002010005 0x10001000100080001000100400800 (.mk 0 0 [0x1500050064005412000200223c2c002753620052240000055713, 0x72230022370000000000543200120005006400020026007200155300526200, 0x250005153200220200122300240072006f6356570000000024120002, 0x1200380000026000000236000000000000002515000524733300122200230000, 0x33002322001200245200320002005400725d7c6e6700000023007232002200, 0x26f620000000000000023004563127900590053620032000252640000000000, 0x35002515007555227300000012003200020053003305450000220012003200, 0x2500055323520032001222740002000000000000243200120002, 0x533240074730000000023125200220000000000235200320022006512005355, 0x72001200025200320000000000002212003200250072000262004515007500, 0x32001200021500052200253435237400000000236452005480000000003362, 0x543400242352002200530033767c007500000062001252003200020000000000, 0x22000200125600060078000000000000320002])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_200_9 : (checkPacked V1_200 VJ_200 8 128 255 255 254 0x1010000000002010001 0x10001000100080001000100400804 (.mk 0 0 [0x52000200133400000023320022004300470000000023126200320002385d54, 0x500533300136200520012020072007c007a007567000000002312002262, 0x73007200150500530002007500436200000063004300026265006c007e000000, 0x1213740000000000000064220032002312531300025200727f007e7700000000, 0x23020072006252003200122216002e0045002629000000330002050072001500, 0x53125202062f002e7c2c130000020000000052022200000000000033, 0x720023005300625200000000001200022200236a0045003700630053521f0000, 0x48006300347372000002120000021d1f0d000000000000000063332200120200, 0x782c001b0026297c003706000000000000000033520062002232000200286800, 0x73006358435e57000023000000000000005202007200621200220066005600, 0x3d3a2300000000000000245200027232230012001500647300630022280d00, 0x24733352020072220012000000000073450055006400636b0047, 0x15000564330200230072120022003224730063007400463600260600, 0x2300133700000000000000520032620002220012340024730063230000000000, 0x727c00554500000000343322002400550036000000007300130072637c560000, 0x5200760073004300656e4e000000000062320052430013365f00000073001300, 0x4332002200337323001300727900261656000000000000002312620032000213, 0x200000000000024330012620032000200630043002273230000000000005300, 0x235200320002004362536f006e000000000034330043220012002462003200, 0x1505237300000000132200120500233362640000000000000000733313220012, 0x235200223200430033000000000005750015137a000022020000000000251200, 0x430033231200130022520032000262660045630056555e00000000, 0x13220012620032350015520043005c0005000000])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_200_10 : (checkPacked V1_200 VJ_200 8 128 255 255 254 0x1010000000000050005 0x10001000100080001000102000800 (.mk 0 0 [0x5262000000000000000045350025055462240026533222000000000222521707, 0x500740054003453007262005200000000640025350015000500540024007200, 0x24007262000000000054002400250015755362322200000000450004001500, 0x200450015007200050074005400345362005200000000540052350045, 0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_200_11 : (checkPacked V1_200 VJ_200 8 128 255 255 254 0x1010000000000050001 0x10001000100080001000102000804 (.mk 0 0 [0x53620052004500720032000000620052250022231400002200630062071704, 0x5200633524023208000000232200022d000000026200632500302b00000063, 0x53006800280065150000005200022274007e007d7c0047000000000000005362, 0x2e2c0000000023020022120000007200622300220000000023003200225200, 0x240014523200220012236302757b000000000262006328003800082f, 0x3700720032222d0000000023000252003222740000220005005400727f000000, 0x25000000000000155300352400140033002232003a3e000000230002003300, 0x22003600260016671700000023000232001500740034000000020023003222, 0x29000700720075792c00000000007400646372006200737b0656570000320023, 0x74730000230022003800370000026000000236000000000002007300260025, 0x236480000062000022000200000000220012000232004500565d640000532d24, 0x6200000000000005003472002200120002620052325523006e6374000000, 0x1200230072003200620052020058600000002252001200630053767c007500, 0x5026300330064001500545332001262006a2f2c7700000000000000533322, 0x7310000000000000350025630053520062022400722e00000000000000450035, 0x52220023001224007200057f0000000000005202002200123237003c3d002d00, 0x2352320022370e000000622274000000630053001200740200727e00000000, 0x122300720022020b00370046000000021200220000001200022200323c000000, 0x74737c00000000000000006400541202633300230062522400530000000000, 0x2200260016060045006669002e23740000000022001202007200000267001064, 0x127e0000520063005300000023641276000062000000000000623200120002, 0x200640024520053000000000023520053120072020056001600000032230022, 0x2322001262003200])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_200_12 : (checkPacked V1_200 VJ_200 8 128 255 255 254 0x1010000000000010401 0x10001000100080001000102040800 (.mk 0 0 [0x12022e0000027e7923002d28000000002200123700060002005333003d0818, 0x22629000000000000000022001233521700430039005400373e000000005222, 0x63542400250046330039233600000000000063523300620200720012222e0000, 0x222000052000200000002000000000000000000351512520032002202, 0x7a73580000000000000063620052320022000200260045283300432300063d0d, 0x1200233300327252000200434564006500740053006266, 0x1200022200452400257500630052730074160076567a006d6800, 0x3200220200120015250033230024002e002d00262a007d0000020000, 0x15003300640054005345002e00262a23780000000072520032220012000200, 0x2400532200323600000000000264005400630033247300720074000616000035, 0x3643003200333f004d00000000000000006352330200720012007434000500, 0x2240000000000000000000500740200647300245452220034006300720012, 0x2300060052560000000072005200020600745616007e00767a73000000720012, 0x2b006d0074005d00000000000000740024632200530002320043003300640012, 0x12007456000000000033233200222800])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_200_13 : (checkPacked V1_200 VJ_200 8 128 255 255 254 0x1050000000000010001 0x10001000100080001000102040c00 (.mk 0 0 [0x5224320014006300222f230400000000000022020012060066160a0026000453, 0x54007500246200520012020000546a0000022800686d08730000000072006200, 0x227a0058006d68007820000000000000000000150532002274006434001400, 0x740034001e006d004768007f007e002e000000000000005472006200522432, 0x5200740017006400240012020028080000000000000012025200540d6b0062, 0x2554001d00740039004700240000007200620052320022200000000062320022, 0x1418000000005202320007005730000002003545730063000000005200022200, 0x730200226200633223600818000000000000000002322436680048000800, 0x2322002462732a000000000072006252220012000200320026160a00000000, 0x220012005202006473001600343d00480027003623002d7a2a060000000000, 0x212394000000000000000640054735224020062120022331600000000000000, 0x62320022000200523a00000260003f59003800340000000000006323522200, 0x232230000020000000000000063720062001200022500353223000000006323, 0x2d00352a000032001230000002263300000000000073720022620052006300, 0x6232005200122273240002000000000000126224005232003400023d, 0x24006222002523524000000000000063237200622200123200023d0048380000, 0x2200120000000012003522002500262300242a00000000000000025400550012, 0x2400520200122300222664000673000000000000000534002473006372006232, 0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_200_14 : (checkPacked V1_200 VJ_200 8 128 255 255 254 0x1110000000000010001 0x100010001000c0001000102040c00 (.mk 0 0 [0x6300530003520200122300720032220024343b0000023e00001200023d003935, 0x37663663335d005955000000620072001200022e0000000000000000005404, 0x222002300376e3e5300000000000000002400040300622200230032, 0x24032200120023273362000000000012000233000300322300224000795f5200, 0x3a3300343d5b00000000026b00760073006763000000000000006300140004, 0x556536d006965000027001700000000000000237200620003220012002432, 0x2333575e63000000000000000000140372002200120004000232230028001808, 0x6200000000000372002200120002320033000000000000140322001200042400, 0x232200241400745453020000000053020012000300527300796f, 0x48030000000000000032002200330372005200126600760074007300575e7d68, 0x23003664000453080000530072005200000054530072005258000012280038, 0x230022320033375300545d000000007200025200125700176e00000000000022, 0x24230804002500000000003322620032000252031c7300000000000000002452, 0x5332003323720062005200220000000032002200336200520064000600, 0x3323005262003222747a007d000000000000533223020052770007180000, 0x33236200520032220002000000000023007202322400050006000000, 0x5200000000000072006222001200520002002336007432003424002600252900, 0x1200022200470027170007001600040000227a001d067d0000003200220002, 0x760016007266006c005c1c0000000052120002221800000000000032001474, 0x2400043300322200234000252b1400000200000000005463520053006257, 0x1200025200322200000000])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_200_15 : (checkPacked V1_200 VJ_200 8 128 255 255 254 0x1010000000008810001 0x100010001001c0001000102040c00 (.mk 0 0 [0x247200622332002200000000233200220003620063535a02550010005d08, 0x23026574620064000000000000006323000333520032722200000000, 0x526902005868140000000200240014000002002400145822002d002c280000, 0x233202002200343d00045258000000220000000022002333003262, 0x62000252003222037300002280007c00000000002200020362006332, 0x2204020000000000000053320033722322000000000033230062220025290210, 0x2079008072000000000000000034020004335200323600262422730300000000, 0x200160005747500000000005463520002005300620400745878007c00000268, 0x6007504000002000002000000226200520002006400690017700000000400, 0x733322002e00262a000000000000533223020058000700000000220002320034, 0x63523300000000000052230024])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_200_16 : (checkPacked V1_200 VJ_200 8 128 255 255 254 0x1010000000008010001 0x100010001001c0001000102840c00 (.mk 0 0 [0x41425002400000014000400000000143300240004340026623a520030227303, 0x7800000000140004620032000252000000000000003500150005340206002600, 0x14000400023223060015002629080000026c0000025c003c002c7c, 0x1d003d0004382308000000220000000052220032230802800000001424000400, 0x52000400327200022433220000000000000014005352000200322a002629, 0x22400220062680058004872001477001f0f0000000032230022720700000000, 0x1400042400460036002656000600000000550015520053000200000000000032, 0x232200240014730063625804000000000000000064630053520002347200, 0x720052320022240014002539230036733a000000006300520064232238000000, 0x73230052020022006300530047553d0a0d00000000000000003300, 0x747d007e73006d6800000000000022020023330062007a76007e0075000e7358, 0x33720052003262227e002f007d230000000000330062320052007500, 0x72233200220035330038002e002d2a0000000000320200220033520000525a00, 0x237200025200320062220024736d000000523300620000000000520063002400, 0x50075790074000000000002003363005323006200325200365d000000000000, 0x6222000232003523780058060076])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_200_17 : (checkPacked V1_200 VJ_200 8 128 255 255 254 0x1010000000000010001 0x100010001001c000100010a040c00 (.mk 0 0 [0x652500150002530073030023006346003600720052620032221404, 0x300020073006555003500630053007579005800575400726200520000, 0x1500052302000300723400532200001262003d3a00325274000000, 0x6600000002000333000000000312021f002f2676790000003200120002220000, 0x62550500000000005352003312238000000000030032120024230039002e0069, 0x3200227e7c0000002200120002006300726e0059005706160000520000000002, 0x635200530069002700676e005900575e007d0000000072567b00751f00002300, 0x7222002300530012000252005400000000000000002433226200320012000200, 0x230003000000550053006700156200636e005c005900575e0000000000336200, 0x33002223000302001200655462006300000000000053520200723200330022, 0x33005212007200222300000000020022322403000717000000000000005332, 0x243302007200625200322200126f003703000000000024320002, 0x6353620052006a0018322f0000022e2c00000000220023001600752a00262900, 0x6f003c7d00000000005300620052120002320022237e7c000000000002005400, 0x12000252005323001d00070063000022001200023900373e000002205f, 0x640054733352005300031200026300620023322a002724720000000200000200, 0x520023120002253200353e006c005c004800382a2800000000000000000000, 0x33000002400000000000002500050323220002123c3f00000000000000000362, 0x2322a3800000023030002180000000002350046005700005236001d000616, 0x6200020023001215000532000062000012000200000000000024032312, 0x30064002473007d0000000000003200332300030200220012620500642000, 0x23220012000232241600380074150039407c0026000000000000221200026223, 0x720062])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_200_18 : (checkPacked V1_200 VJ_200 8 128 255 255 254 0x8010000000002010401 0x10001000101000001000100000000 (.mk 0 0 [0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_200_19 : (checkPacked V1_200 VJ_200 8 128 255 255 254 0x8010000000004010401 0x10001000101000001000102000000 (.mk 0 0 [0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_200_20 : (checkPacked V1_200 VJ_200 8 128 255 255 254 0x8010000000000090401 0x10001000101000001000106000000 (.mk 0 0 [0x5432003500460036163f337900000000003200126200637300263300022d24, 0x32000013001200520035000000000000051254000263006252234f75000000, 0x5232002200120054007e00360d0000000000131200722200230002620052, 0x21200150563003500326900570048004f39005d5400003200120002272300, 0x2400000120822004750003000260072000000120002730072000000000000, 0x5622300540200220012531300522600000052000002000000001362320012, 0x2b003f003c2300130018000000530013620052000200000000000000250015, 0x3e002d0e002f3000000015122629000000000000520032220012000233620063, 0x2e002f2c001606000000000000330052001332005300650019003c0059250035, 0x5200123200022500220035543300130039004623360000000000050002153313, 0x39360000000023120032000200352200150000020000000000000000006372, 0x523300130072003200000000000000000263520012320022542500353300134e, 0x72006222000200280008003727004700360012321800000032020012000000, 0x33020072006200135222003200123f006c005c007b006b003b2d00000000, 0x5222003200020076790017007300120007005730004000360035392700000000, 0x33001300627200])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_200_21 : (checkPacked V1_200 VJ_200 8 128 255 255 254 0x8010000000000010401 0x10001000101000001000106080000 (.mk 0 0 [0x520032220002626600000000000000003424130023633352225e0515, 0x5333002372005200322265003f0f0000000000003300130200630072222462, 0x23002e002d240029250000000000000022002558002800567462246c00000000, 0x533372006232000200522274005400000000135202003200530062, 0x44520053130023330034020072000722270037402b7600002600442d24000000, 0x5372320002130033230062005226227b00807400000000000000000000, 0x7255000000530052000000003222000200440034005200630055130000000000, 0x223200520063000200000000000024530033220023005400446352006200027f, 0x26e006b650000000000247323320022005200630053001300000000236200, 0x20079005c00780000005200620066560007000200737f7200000052003222, 0x33230013440054735200530200000000003424730052006300530032220023, 0x232822000000002352006200322200027e007b000000000000000063320022, 0x54003300340000233272000000520073330013020000023b00003200352f00, 0x32007202000000000000000000267400646300235200061624530036])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_200_22 : (checkPacked V1_200 VJ_200 8 128 255 255 254 0x8010000000004010201 0x10001000101000001000100000400 (.mk 0 0 [0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_200_23 : (checkPacked V1_200 VJ_200 8 128 255 255 254 0x8010000000004010009 0x10001000101000001000100000600 (.mk 0 0 [0x52051200250022000232002700080048003d340000322e2353632974, 0x1532000000003372000200030062003200260016550065003500250000000200, 0x150005002572521234000263002200033253000000002512000200, 0x540012620063530052567d7c7579000000000015000500621245340022000000, 0x20000720062000257006c00656e005c00555e00000000000032002200026400, 0x7003767761d00000002001200030072006353005400000000720052001200, 0x54340024632300035300620052007e00000000000053005262000200470503, 0x5e7c000000005222030000000000006333000323645200541202800000000000, 0x3200025e005b5500000000000000000073332300035200320022006362005512, 0x2300520022320012000267006b006965007a0000000000006333000323126200, 0x72520062002200021216150073006f63004d006900680000000000330003, 0x2627700000052003222001200026e0000520032001200025b006b0000000000, 0x356005c5f0000000000000000233200220054030073006353720012005200, 0x3362000252003222001208000000000000247200223200120002005400666253, 0x57002575006c00656e00000000006212007232000236003b002b7d0000000000, 0x5c004800550000000000000024720022320052000300540012000262006300, 0x362220012000200243200330025006c])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_200_24 : (checkPacked V1_200 VJ_200 8 128 255 255 254 0x8010000000004010001 0x10001000101000001000100000608 (.mk 0 0 [0x62520032222b240000122600000000000000230003335222246300625e1505, 0x24003f3c00002235006f1f000000000000000000006400341200726333030023, 0x63530033230052000300627d7455000000000000003400723200522522002a, 0x52001272800000000000000063620032220012030023337200525b000000, 0x6500000062003200225200000000000000221200243400350064630300737700, 0x7a006e000000003322002300125200326d000000003300235222003254740069, 0x2400005200000000000000000023320022003424720052001262600300737e00, 0x231200227200625266005645006400540035030000330034005373007d740079, 0x53003424330023227200526255002e002b250000000000000000000000630053, 0x1600737406220012030064460048006600627200001200002200000000006400, 0x52006828220000120000000000000000000036530032006333002324002600, 0x2d3300392f000000000000003574002363126200640053007233004800380054, 0x6352006233000312230032364d00000000000062005212530023003200723400, 0xf002e2300290000000000632300035212360000623b003c3f00000000000000, 0x120700272400000000000000000053720062320012003367006c005c742c0007, 0x3200332345003400030035370017002612000000000000006323000352, 0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_200_25 : (checkPacked V1_200 VJ_200 8 128 255 255 254 0x8090000000000010001 0x10001000101000001000104000400 (.mk 0 0 [0x350025240000522e2c0000225400000000001364222400720066151205001909, 0x330023000362005200327224002600156674006a2200540000350025000000, 0x3200221254000000000063520053000372320000000362005200320000000000, 0x2500450035003c7c007872006c005c007a2f0000006200630072132e2c000000, 0x6200521200652200250073787c000000000000000000135232002400530312, 0x621264003400656e005c5f730000000012320045003400337200227d000000, 0x62322200000000000052321200630062652a0048722500000000000022, 0x523200337200000062320012005200330036004d0029004022003c3f00, 0x393c007800000000321200220055006472257c00000000000312220075620000, 0x522e2c000022540000220024003605021500000000002200121f003e007300, 0x73000322002333003200000000000000636213000300522200233324003200, 0x372320052006200690080003a00757422005400000000000063006400535213, 0x2e2c000000000000231300035222025400003200000003320000000000530013, 0x250073787c000000000000450033723500253224007a00272f00000000021303, 0x246332003372006200520200227d000000002300031300320038006500552200, 0x220002320034002500560053005262006a00656e005c5f730000000000000003, 0x364002302005200362400060034130033003222003c3f750000000000007200, 0x250007001322000000000000320302062a004872000000020000000000000026, 0x2200000000000000230200031352003300323f003b2275000000000062320002, 0x217003813000322160045357c0025000000320002])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_200_26 : (checkPacked V1_200 VJ_200 8 128 255 255 254 0x8810000000000010001 0x10001000101080001000104000400 (.mk 0 0 [0x4b39004732003300120002000000332200120002354f2300240040003c002538, 0x22003400262a001002001a0028000a80780000000000000003520022005b00, 0x56d005952005a5d750000000033220027000717000000001300030062005232, 0x22720013000300620012000252575300595600000000000012650015005500, 0x5c58000000000033000300520012620032006455003554000000000000006332, 0x4633300130003620032120002006424230022266d3d005b55006000, 0x66424004600260000220002005400730072001266006b6500000000000000, 0x1707006b650070006c00000000026200646300690073000000006200630072, 0x33001300030032020005450035002500640072242300220026001606, 0x240004146300132300033200220200330072001256005b5500000000, 0x1252005400730000000600745400460026000000])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_200_27 : (checkPacked V1_200 VJ_200 8 128 255 255 254 0x8010000000001010101 0x10001000101880001000104000400 (.mk 0 0 [0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_200_28 : (checkPacked V1_200 VJ_200 8 128 255 255 254 0x8010000000000010111 0x10001000101880001000105000400 (.mk 0 0 [0x321200350037477c53005e005755000000000000330023036232001222151a, 0x372005200322200126200640004000000520022120062000000000033220023, 0x27006965000000000023005212320033370027007600736700000000006300, 0x6800470076007300000000000000720032620052001222004764370026002529, 0x313720062005232002200450004257b2b0000000000540004520053630062, 0x40002d2a00002215000000000004320022130003180015300000000000005333, 0x52000000220000000000220023522400030029003400270046003e003b330032, 0x330013000300620052000000032300])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_200_29 : (checkPacked V1_200 VJ_200 8 128 255 255 254 0x8010000000000010101 0x10001000101880001000105000410 (.mk 0 0 [0x130003007222230000000000000463001300030072006232120022235306161a, 0x230029260000000000240026006353005900576b001864006600131000000000, 0x5300620004003332032f002e2c000000000072001200330003006200522227, 0x720062120022250045005600370036150035343200333e000000000000346352, 0x64736200521200322200342400263853170700000000000000000000230003, 0x2500157400640024330013000304122300224563006200000000000000, 0x30062720012002300322b22002a24003e004636000000000000, 0x6252220400550025355300543f00000000120400130034007333003257003e3c, 0x1335150025242200232e000000000000000000740064001263001323000300, 0x52120022002430007d7c150000120000000000000000630053006252005533, 0x6800737e53007d7b560000000000000000000013623200030400735300330072, 0x6374607b00696600000000000000000000633200332200120023137200030062, 0x79240000000000000000000072532300623200220033120013000300520057, 0x252b00000000000000000000131200030052003262532200233400043300392b, 0x3c3f002e30000000000054002252004500363900150034005500783300380074, 0x45397b100000005200000000002262000616006414000052362c0000557300, 0x5303006200523b003e33000000000000620022245300230072005256330046, 0x1300736352005300037200620022000424280000000000630022521535230000, 0x23000300520022260006160036003b3d00797b00003200000000000000000014, 0x53003700760065450015007325003533227b0000000000000000530062331300, 0x61632003b00363d00454b0027070079000000000000000423001300035200, 0x637252320053003300000000000000000053130023006233005226, 0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_200_30 : (checkPacked V1_200 VJ_200 8 128 255 255 254 0x8010000000002010001 0x10001000101880001000104000500 (.mk 0 0 [0x2e2c000000000000000023120002002253001300030062520072387c2c0717, 0x2200230035330000000000007362003200020063002252330003230013002426, 0x531300035200622200020023120032003533240000000000120215000500, 0x62005200631300030072320002121533003a0035392f002e2c000000000000, 0x3700353e00000000001234002400023200333f006c005c2d7c00000000000000, 0x130003026300335200532300220075006555000532391500, 0x200120022520003001500133324000000000263003300640003530054000000, 0x63723200])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_200_31 : (checkPacked V1_200 VJ_200 8 128 255 255 254 0x8010000000000030001 0x10001000101880001000106000500 (.mk 0 0 [0x24730063000452007a0075005e002e000717003c5a79003733002f2302, 0x3540034635200530000000000523500150055002500644500246300000000, 0x6403000462530054262833003600053d0d007400342f002e2c00000000, 0x240003141600730000523b006c005c0000527d003c3f00202d00000000000000, 0x3003240003c00353e0000000000000000336200520013220005002563006400, 0x22250005150000000072006200045300232500470027003637000023001300, 0x3300000000000000620052320022554500732300000000000023046200525532, 0x130003260000521f7c00000000000004720062320052230013002200070003, 0xe082000000000006300132300723200220033000353006200527d0000005233, 0x2400320037000500033300344000000000000062005222130078030073007200, 0x6300137252006200220004])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_200_32 : (checkPacked V1_200 VJ_200 8 128 255 255 254 0x8010000000000010221 0x10001000101880001000106020500 (.mk 0 0 [0x2272006200130003230000000000001463001300030072006232020022235316, 0x20003530052787c0000000052020062220023700e2000000000000063333200, 0x231300030072006200523202002235003300252600733a000000000073620063, 0x66000000000033001303002372006222360000023c32000000000000000053, 0x6353000000230013000302002200000000230013007202000300620052560047, 0x7213000300627e537c5600000000000000001302002232005403007362005200, 0x2202007200730013005200650035450055646200630000000000332200230200, 0x2700008007368006f7c006a66000000720062000000000000000023033200, 0x2000002000000001300035200320200000000000302007252335800626300, 0x220023000333141500720002003c7b0039320000323a002e2c007a0000, 0x52000000])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_200_33 : (checkPacked V1_200 VJ_200 8 128 255 255 254 0x8010000000000010201 0x10001000101880001000106020520 (.mk 0 0 [0x240014630022000000000000006434005262006323002414007300656e531707, 0x53001300030200226300642300242614000000000000330003022300130034, 0x6200025322002364005400663324000000000000000025001572005254006233, 0x646200525300023400033372322f0046002e2c0000000000000000030072, 0x320022003536000000000000030200227200730013237b002926000000000000, 0x6714000000000000000000646200525300220002340003337232250023000000, 0x265357000000000000230013520022003200020053030073007262006800267c, 0x22003300035202000000000023220003520077004700027200737e0000220002, 0x23001300030273007200550035001524003433003200000000000063233200, 0x75000300343d002d7b130073006e005c007a006d6c002e2c00000000000022, 0x520200620032220023001308006e0027660000006200000000000032000222, 0x4756000000000000000000343322002373000352005302001363240000000003, 0x25745d0000020000000000000034005200236332003300035324020022002d2c, 0x3330034240025740065000000000000000003720062000252003235242200, 0x2362000252003200532277007d00790000000000000062320002220052, 0x52032200237300130224002500550000])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_200_34 : (checkPacked V1_200 VJ_200 8 128 255 255 254 0x8010000000000010001 0x10001000101880001000106020700 (.mk 0 0 [0x4000332630053002252004500360055001500343d003c00783300380074252b, 0x363f000000130062005200032200322e7b3000000000000000000054131400, 0x2e006c006700656e00100000005200000000143200220033000032102c16003c, 0x523b7d7b00000062005232002200000000000322001300720015051e007300, 0x32002200000000001514370047007600360072003433001300005232003e4000, 0x745414000423001334326300330003532a7200000000520013000323, 0x3200640003002200542a00780038280027003e33003424730000040000000000, 0x3006215130000226e006b7079000000620052006333003600000000000052, 0x2203150f0000220000000000000000000024140004320022235463520053, 0x62222f0000000000000023001332002200033300343d2c00462a0000231f00, 0x32001707002900270045003e2a003b3500000003320000000000001452330463, 0x13000000000000000014000423001334326300330003532a7200002200000000, 0x520075050036001532004500742f7b00000000000003352200150500740800, 0x33620063001315230040007727003c003700353e0000000000005303720062, 0x5200220000000000005300521400043300230034033200220000000000320022, 0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_200_35 : (checkPacked V1_200 VJ_200 8 128 255 255 254 0x800090000000000010001 0x10001000109000001000100000000 (.mk 0 0 [0x62024300000015050003000000050013030a0000051b00000015050b004342, 0x53006200000012000233003268000000260600165f5d00003500050032000015, 0x6c6800780017007f63130c000052003200231c00190900000000130012020003, 0x161533002606006512000500520032000000000000051223006200327c00, 0x32230c190000003200220005002e007812000000003322000500262900000000, 0x200150000000045530005000600350200150062005223031c00000000150500, 0x1552005363000313006222002505002f00280200000000530033001532290000, 0x25001505003200221200000000522202030000000000000000])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_200_36 : (checkPacked V1_200 VJ_200 8 128 255 255 254 0x90000000000010003 0x10001000909000001000100000000 (.mk 0 0 [0x32000000000053004332003300032300130066566974000f7f7219001a0012, 0x53230013326e6a5a007303000000000000230003326300432400272a001500, 0x13320000000000001500055300743200552400272a002e00135e005c000000, 0x235c000000005332236d5a6a13000032000032000000000005001500245323, 0x322d2a00000032000000000033243200230034630073006900003267005600, 0x53003343002332001526004600642e0000000055006343005300353200332700, 0x4300330053002300353200156a00290066694d3d2b00642400000000000500, 0x15002432002223030000330032000000000000530033320000002332000000, 0x576200555300520000227d7b13000000001500050034332263000000050034, 0x5200000033527f00005237733a22000000000000000024220500640065002575, 0x5536200520000001500743400240035000000001500050024640034330066, 0x757b1513000000000052320015007400085800647300530000520000000015, 0x2463227b007e007d750000220000000000000563520062740065550053, 0x227d7a000052006300760007005300000000007300630053330023522200, 0x236900801d7e0000000000002352000564004332002224006900370059002777, 0x640000226a6d5d1e0000000023002262005200000000056300730015000a0066, 0x620052332200250053050065237469005900000023320022, 0x25550005630053004374006400000000000024007323326900565d00340000, 0x7300630023006d6a00535200000074720062005200223f0f0000000000002224, 0x687600562433735a0000000000000000003500252215000500745500643324, 0x340056000000007400320023005300642c00272a7200000000000000056422, 0x76060036743400260064002432237200000062320022000000002422330036, 0x52290017002673006300533322002300000000000000002500051500270017, 0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_200_37 : (checkPacked V1_200 VJ_200 8 128 255 255 254 0xd0000000000010001 0x10001000909000001000100000002 (.mk 0 0 [0x520072790067166400000000000005246352222f2300000035002515000553, 0x6200650006000000320022626f6d003a00000572007763000000000000052462, 0x22730015257400777a00763400240600050000220000000024320022, 0x665002515007500457400640005007700355562732200000000, 0x33520032000500747362006300363d2b0000003500251500520005000005, 0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_200_38 : (checkPacked V1_200 VJ_200 8 128 255 255 254 0x90000000008010001 0x10001000909040001000100000002 (.mk 0 0 [0x33002362005200420032220000002200322479005b20001f008072531b0e, 0x22330000723e0000420032000042000000006232740017776500753400000000, 0x2200005200420064007600660006000000000000720062322800520048290026, 0x3200530055007300757400640066160000000000642300345365003500733e72, 0x73320000005200420032740064800000232f00000000005263330023004200, 0x25742473006352004200533300230078650075000042643a00180000530064, 0x3300230035723200000000330032730063005300236200000000000000000035, 0x242272620000000000002524003300532216000600650052326e1900000000, 0x3400240073005522000000000045350074230033320000000023001600730634, 0x22580038006433280048002d2473000000005332220000000000002553233200, 0x15346205002533420052003200000000000000001532050074005200427200, 0x2300246222000000003222230028720f0000221f780080007d74000000000000, 0x42003200537255007522000000000062007232232200000000000053003432, 0x2232240500750000000000002352])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_200_39 : (checkPacked V1_200 VJ_200 8 128 255 255 254 0x90000000000010201 0x10001000909040001000108000002 (.mk 0 0 [0x2400007200623a00000000000000006472006263332200230052322400260515, 0x327223000300000000000000322238006400480047270025722b004636, 0x63002362530033223500257400643224170e000000037200620064005200, 0x340042003223006200246300730000327c722200000000000000, 0x7400520064000000000000326200420033004774006422370028002700453524, 0x300720033230052006c740064000000720075])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_200_40 : (checkPacked V1_200 VJ_200 8 128 255 255 254 0x90000000001010001 0x10001000909040001000108000202 (.mk 0 0 [0x52006400730042005300327f0000006300235200420032780000236e72221e, 0x35002558001800555e0000002400530023322f00000000532332280000002463, 0x246300230052006400320073004200000000003300235200420032, 0x550045633500000000246333002300620032150000323000004280227205, 0x743200000000000000253274007523006200290007060076630000336400, 0x33002324002600373a225a7262000000003322002362005200426500002200, 0x7332005200420023530063220000230000000023320035360045000000, 0x730042006333003200530023220000])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_200_41 : (checkPacked V1_200 VJ_200 8 128 255 255 254 0x90008000000010101 0x10001000909040001000109000202 (.mk 0 0 [0x330052000000031258000000000500725200031200133f00000062260028423d, 0x2372006200130000030062053f002e74003700502c4200000003006200120023, 0x1262250052153200333e0e0000122e0000522f2c0000620000000000, 0x1240006c000000000000000362007232001200330052003626002515220000, 0x16230000620000000000136200521200320003233f0000006232200000122900, 0x3200220053001312007262000500260006])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_200_42 : (checkPacked V1_200 VJ_200 8 128 255 255 254 0x90000000000010101 0x10001000909040009000109000202 (.mk 0 0 [0x787c550000005200331200321716000000002200123316151e0000123e3c05, 0x6d00696500000052004200322200000000622200120032530046003800001258, 0x22120032006300330300737b001d007a00787c006e0000000052002212003262, 0x322a0080007a002800462c74000000031200327300790000000000000052, 0x231200223218080000220012000000000052004222001272001d0032, 0x220062005300423200000000622200232f0053000000002352223f004200353b, 0x720062002212520042003264005800537c0079004676006e00000000521200, 0x2515000000002212003616000000000000220003520062742453000000000000, 0x300133306001600550064242b7200000000005212003200530003004213222e, 0x23001332127f0000123e0e00000000000000635200420053006200220073, 0x533322001203002300130062005200423200000032220012550000, 0x53620000527d75003e3a122200000022650000000032642400230062004200, 0x170700030000323e0052130000520000000003525500000000130035000363, 0x4800260018002d24003e33000000620000000000636200533300233600385a, 0x3a3d002e001700007200620073000000000000520042003262006427001728, 0x5200226f007d005f133f0000523e1f3c000000000000003212452b0035004737, 0x4700000033001363006257005c5e000000000063002322007200625200000024, 0x520000000000132372006200520022006700450074003200002258005975, 0x45007d005c7400640000000000000074006473006362330013002524005323, 0x6300335322002300520000000000003300136200522200232e])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_200_43 : (checkPacked V1_200 VJ_200 8 128 255 255 254 0x90000000000010001 0x10001000909040001000109000302 (.mk 0 0 [0x3f0000121735390000000000000000003225001555740065051200807263340f, 0x63521200070045460006160015003200260025242200232e00, 0x2400000000230022620065000616003612000000231200220500002240150000, 0x122200232f005c24003e0053000000000072006232005222002d002b, 0x6232220012000000000063622212003200374707000022105f005c0000123e00, 0x32001262006300000000006333006272003200122200230048001500000000, 0x3500250015220524330053620052007264000000242200726f12000000004222, 0x47005700156500555e0000000000630053332200236200526e00000000000000, 0x6300223200530062722d00302400003200220000000000620022007424, 0x650045003352003222002500530042005500157205630080697400, 0x634200533300620052002300322216000000000072005200422305003200, 0x250015005223057200620064000000220023620052004200630032000000, 0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_200_44 : (checkPacked V1_200 VJ_200 8 128 255 255 254 0x10000000002010201 0x10001000109080001000100000000 (.mk 0 0 [0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_200_45 : (checkPacked V1_200 VJ_200 8 128 255 255 254 0x10000000004010201 0x10001000109080001000102000000 (.mk 0 0 [0x6300533322002302007200000000000072006222000232230026295f006f061f, 0x250005006300542200230034720052420002005374246f000000000073005200, 0x50000002200230034000232003700277424565f000000000000003500, 0x7c66000000220062000252004200640000000000006333220023520200726657, 0x720002625300420052000002000000007300633300320053220023007d, 0x6300530023225200623f020000000000027333003200630053220023007200, 0x73720000000000000000350025150005642473006362220000222a5f000000, 0x671700453500000000000000003500251500056454223300342473000000532a, 0x27172415050000000000000000000024233200220033635200533800370027, 0x7600801d72343a00000000000000646342240062003200537222330000000022, 0x620052000000000000003522002553234200326400730052240000325c000032, 0x3f0d20000000003223722d0080740030240000007200622200000000002300, 0x34420032005300523533002500000000000053420052002234723223, 0x23620052003222004275005556007800000062006700450027007a0057007800, 0x5372006232230028004574000000000000])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_200_46 : (checkPacked V1_200 VJ_200 8 128 255 255 254 0x10000000000030241 0x10001000109080001000106000000 (.mk 0 0 [0x53004363003323520062220024007279000022130000220316000217, 0x7500005235003f002d76243b020b0000002200252b0000007252002200620000, 0x50064630043003300252300000000004300233300135400530055006700, 0x5333137200622f0000000023001373720062282c1f0000000063003352230000, 0x72007d7c57000032000000000023001373720062002224000000000000635200, 0x22005200550005750054587c0070006a6700000000005200732322002400, 0x620022240026002f2900282c00000000002313620052227f0080007a000000, 0x3700252910020000000000006300530013725200622423002200000000007372, 0x737c2600005246002e2c000000000000244300130003002300357900774500, 0x282c000013000300000000730033520063005300033600130000000023001303, 0x23001363006222002500050003152d0000000052320054006600230035360026, 0x2300037232002264006200527d00000003006222787c0000000000, 0x7200000000030023320022005200663700000000030023320022620052670057, 0x372006200320022007324003440002d7c0000000023000300622200241500, 0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_200_47 : (checkPacked V1_200 VJ_200 8 128 255 255 254 0x10000000000030201 0x10001000109080001000106000040 (.mk 0 0 [0x63330003522700000000000035002505001554630053521300000063522d2402, 0x3001600545228003600000000003323000300250064522b37000000000064, 0x546300535203000000005463005352130000523d000000000000633323, 0x6352330043000000000000530033055200250073005463004323002e00372900, 0x25001505747232006463230003002257000023000300226713000000000054, 0x6269000800740072730000005222030000006372006200000000000000550035, 0x55200623200225423006e6374008000000000005333522200000022, 0x230003220000222f57002e270000000000546300325200532300000062005200, 0x63000552230000000000001505620032006333000352240000000064730063, 0x23000000000533003200036224000003220000222f0000000043003300620003, 0x5233004300031500050024002523002a00373f002e382c220000000032000362, 0x2d000b160d0006002e2c2b0000000000235224730003000000000000000063, 0x5372006200752300060005004300000000000000320300233d0008003a0046, 0x6352])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_200_48 : (checkPacked V1_200 VJ_200 8 128 255 255 254 0x50000000000010201 0x10001000109080001000106020000 (.mk 0 0 [0x54003606026414000000002414003222000000002200241402525f0000054253, 0x363f331400005400340022000000540022020000000072005200220056006200, 0x2000000000005620072247300000000520054730072006224020042321c00, 0x3e3b002e003a00353d006a00472a0018002d24000000000000005462247342, 0x520002640054003e00626900470000000000000000156462005232002200542b, 0x2200320269001800160035002e00260600000000000025320035006500067300, 0x7679000000000000000562640054730063233200022d24000000000000000534, 0x540064003223003e002a3a400030003606000700000000523200220054000502, 0x4222002377004700675e006d005a640000000000000002006200564600160025, 0x320064230072620042220600000000000002003200050018007200, 0x3606000700000226290000230000020000000062004502004200720052325f64, 0x4200020032002200180000000072420052004500153200221600000072006222, 0x38270076003606000000000073640063007500172500353e0047000000340052, 0x420022006372160036263a100000000000000022323400526200630016, 0x25390036263a00000000000000634200227200520002260036343218000000, 0x220042000200000000000000735200630200720062220042003c002a00170028, 0x6434733300236222002a3c24160000223606000000000064346200720054, 0x6300722400252332002240000000000034730062222933000062000000000000, 0x540052007600006258005f003d600059000000000000150005005200647300, 0x63320000005432003424002d2a72000022000000000000730063622423320022, 0x7400002377000000332200231f007d7a00000000000036650005340054007300, 0x52003322002500566424000000343300000052002432002223])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_200_49 : (checkPacked V1_200 VJ_200 8 128 255 255 254 0x10000000000210221 0x100010001090c0001000106020000 (.mk 0 0 [0x34643300003230002d240000000000003400141362220023000300720063241f, 0x2530033005200540000000000230013003222000200])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_200_50 : (checkPacked V1_200 VJ_200 8 128 255 255 254 0x2000010000000000010221 0x100010001090c0001000106220000 (.mk 0 0 [0x23000332002200142462450000000000246233000322003200231355003602, 0x2362320022000000000023000362320022240072000022255400000000, 0x1433220023003262006300725700736500000035002500150013625f00, 0x677000757b17130b000000000032002200130300730074640054620063000000, 0x630062727e770000006300627200735500002200000000000500647263006200, 0x6453620063000000000000000000001424530033220023544200450015050064, 0x14634200520000000000000000003424007333002372005200420032220014, 0x234200522200050072003200650074536200630000227e7300000000002322, 0x3422002453003200334200542300620000000000000000542433, 0x7200620052730300000000000033002300034200327362220000007372675f1e, 0x4233003222006200530064737200000042003222007200000000006400345433, 0x42006300130074006472675f000000000000000000003500250015055424, 0x14007472341300333b0036001505000000000000130003420032630064622200, 0x23130003322200420030003f243600000000000000000023420052003222, 0x2403006300234200531314006268007375722700000000, 0x642400140300630023421353003272340052003338001808002822, 0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_200_51 : (checkPacked V1_200 VJ_200 8 128 255 255 254 0x10000000000010221 0x100010021090c0001000106220000 (.mk 0 0 [0x20023000500350013005700525f0047007572007a00737e6365006f006a66, 0x2130014530052004262007300487d0000020000000000000342003222, 0x200000000000000423200224800232f3300023c003524540000223f36000000, 0x6200320003007242006300520002000000000000337242320013250003002200, 0x63003200135300330003230022580028000000003223002253686202000000, 0x73006e004d005c0000000000723200520022583e004d005b00735500000000, 0x5200347200737b3b17130b000000000000145300132332002200330003005264, 0x220555005279720073770000000000000000241433003222002300, 0x7372675e1e00000000000000240062330034003263007200535e005838780000, 0x47002855007358005b0052603e00003300000000000062004200322200030052, 0x4200223200000000000000000023720003420022131400153253003300, 0x6579000000035200537f007a0000000000000342003262330034140053003500, 0x63520053000302000000000000330023000300132224001400250274, 0x3420002630068004846003600540052586d0000001500056500027d7477, 0x6562005b005700520000227000206917000000001372005200220200000000, 0x5200420032621300230078007514220000000000004200320003230024140022, 0x22000363520042005357007472000200000000000000337200])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_200_52 : (checkPacked V1_200 VJ_200 8 128 255 255 254 0x10000000000011601 0x100010001090c0001000106020020 (.mk 0 0 [0x25002226230000000000003342000200530072231c00222c006238005d00083d, 0x2006d00626c3c002252585d0000000000000000006333720013420002152400, 0x62220032006423002400760036461400000000000000330013231442003200, 0x6323380000000000000000646300537200621300332322003200006235000000, 0x132300620052425f0000000000000000340024140232002200421300620056, 0x720000000000000023221463000200643400322700373a003300000000330032, 0x545334140073630013250024320033236a2a7202000000231300, 0x6400541473620052006300135300332300243e3a220000000000, 0x2a0000000000000000146352230013002a0048005524002c003f005c00343300, 0x736200520063530026003500153414001325002432003323002e002d, 0x2300000000000000002232624564005400230076003575732414000000000000, 0x543453003300137232004200226200730063002625])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_200_53 : (checkPacked V1_200 VJ_200 8 128 255 255 254 0x10000000000010603 0x100010001090c0001000106021020 (.mk 0 0 [0x2616001500650055003545740024230013343253002d2a6372, 0x24730013322300003200000000000034003300550015140532003500254500, 0x73001375006700473700151e00070036003433401000000000000000251434, 0x2200736257008000757b000037002700175e6000000000000000006300535222, 0x3335290028362300263a22000000006200650025550000000000002313743200, 0x263524002f002500003300132723002d2a000000000000000062005200635300, 0x2524002337002f3a2200000052000000000000000052333214730013007400, 0x135200151400353d0000000000000064546352005313001400730015, 0x1300740033243f002e23000000006200630033005234362900005228, 0x6400545334141300736200520063000532003a27002d2a230000, 0x320000140013000000000073001326003600450074240038352b002f00250000, 0x33001300])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_200_54 : (checkPacked V1_200 VJ_200 8 128 255 255 254 0x10000000000010601 0x100010001090c0001000106021022 (.mk 0 0 [0x6200724200322200230074160000000000642300247200626356570067171413, 0x5b00470025050065006a690000000042726307000000000000350025001505, 0x23002272007400666900262900000000002200236200320066005e004d, 0x720075557b006a670000000000006300322200230062720074657b57071d0000, 0x35002f00252b007a000000000000007300533300420063003222002300740052, 0x520072222f0000006300530064722a27000000000000230024380028004522, 0x72006200522230001e00252b000000000000532372006232221600000062, 0x36005200333f007a770025000032000000000000002372006232240045223500, 0x630062757257000000000000000000640054346342005300627223002400, 0x73533322002364004200637c00380052006a00785872670000, 0x222324004200333e008074001f0e00000000002300242c72007a0028220000, 0x720062320000006300720062005200230078002622002a240000000052, 0x423500257400540032226e000000000000735333620052004200630023003222, 0x2200000000000023002200757462004253005400527200737e640000000000, 0x730053007400265d63000000000000053300232200720032622400266d160000, 0x66240026057200757300530074000000000000350025050072420023003222, 0x32240026732300000000000000000000350025644200543300230062003222, 0x7600350500757224002c10732300000000000000000035220025053342, 0x62660025630053003300000000000522002500524234002464007f002f0000, 0x24724200322205])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_200_55 : (checkPacked V1_200 VJ_200 8 128 255 255 254 0x10000000008810201 0x100010001090c0001000106020420 (.mk 0 0 [0x153253007f2b4500252372020000000000000024720062002202236300533308, 0x7e7b007573000000000014000000000000000000350574543400241463000300, 0x5303000000000000000023320022005300036200520064551500000033220023, 0x340024237200622200143e0000000033002300322200140080005272, 0x7200002300000000000045003500256400142433002300347200620073223200, 0x1524730023423372003222680000000000000000546342006424332200230062, 0x24730023423300620032220076005472006f630000000000000000, 0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_200_56 : (checkPacked V1_200 VJ_200 8 128 255 255 254 0x10000000008010201 0x100010001090c0001000106820420 (.mk 0 0 [0x2514002423743253002763002d2a0000000000000334003332002463237f7202, 0x34320000000000350500643200151400250000000000000000353400150500, 0x22005200636e005c2b5e005a002a77007d7a0000330003003200000003, 0x53002300033300620052220017007828002a7e00000052221f0000, 0x54000000000054730053000352630064005b006a005600656d0000225a005c5d, 0x800000000747300030064630000000000000024730003001464342332002200, 0x34320022230024641453000362005200636e007e007d002d2a78, 0x240014032200320005543300340074005264006c005c00000000, 0x42030032220062720073007400636564006e1707000000000000555224332200, 0x3300230032227463037500807b5700000000000000000024330023, 0x14630042030062000000000000005342003300627300322200036400637200, 0x3006500730000227d000022807b00002270006a670000000000332200230032, 0x5303004200630052000000000000002372003200240014530052004200632274, 0x33420032220372006266007564006c470037005c73007a000000000023220014, 0x720062223e20000000000000334200233200227403000000000000000000, 0x2e270000000000000000006463330023420053006200327224002c22003d3400, 0x72002523002a0005037500000000332200230072005242003200577f7b002f00, 0x570005000000000000330045420032003500057200787c55000000000022, 0x53620052004245320035000500730064140015007433720022252b, 0x32003323222c3a003b0045003e350000000072001600050073223530000000, 0x5323320033370005000042002200000000000000000024030063140073005342, 0x34])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_200_57 : (checkPacked V1_200 VJ_200 8 128 255 255 254 0x10000000000010201 0x100010001090c000100010e020420 (.mk 0 0 [0x230024261400000000000000332300135202000300620022260036002e2c1707, 0x737c2b2400000000000000250015720062005234020022007300130003630064, 0x2200000000000000545362220072005200320002030023137e000f00, 0x646200523424130003332e0000000000530003337200620052322f2c0200, 0x32002200333e7c00000000000000221300720300737c7b002934260000000000, 0x7774222c000000000000533300037200620052320022250023000000000023, 0x2500237200000000000342003200620052007200272400290073006500550025, 0x42530022340003337232000000000000000000646200520042533400033332, 0x7600730000002300130200720052003200226e00267c67140000000000000052, 0x1300035202004232230022002400333e46570000000000020013030072, 0x342002200026e6c2c000000000042002252330002003224002300000000, 0x200230003005272280000000003020054640023730000000200726480007a00, 0x52020000003200020063005553005a005800620000002463002300036d000000, 0x2235002700560045240025005500000000020062220025740866000000006200, 0x6500000000320034382c47560000000000000000330023001352020003630032, 0x63003300234253000300322200027400527255005d4d000002, 0x5203220023730013022400250055000000220002004524005377007d00790000, 0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_200_58 : (checkPacked V1_200 VJ_200 8 128 255 255 254 0x10000000002010401 0x10001000109080001000100000200 (.mk 0 0 [0x250015057454002434630053321200227223002629003f160f, 0x2300000024223f00000000000074630032005300627200520012232200000000, 0x600262422000000000000000000003424635200533212001808007800777472, 0x5f6f1200000000000000000000003473536200520063331200280067170027, 0x3500250015056424730063622200000062222a5f00000052220000322a, 0x2362003200225352005407006600456500730072000072006200000000, 0x344223240062003200537222630000000000322200270724051500000000, 0x32003400620052237224002c0000325c0000322600300d22646a0000000000, 0x72005200420032220000000000220053720052004200757424000000000000, 0x2534630053422200320062005223722d0080740030240000, 0x32220025006463006200530055722300000062223b0000225b0000226f1d10, 0x5333002372006232003536000000000073324636005200280000000000003442, 0x32005300627200522336002874000000220023560078005500000000000000, 0x63])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_200_59 : (checkPacked V1_200 VJ_200 8 128 255 255 254 0x10000000002010003 0x10001000109080001000100000600 (.mk 0 0 [0x25740064003323000322002400002213000000332300130003720600120717, 0x1b00000000000063430033230003522200240072000000000000630052530043, 0x32300436452005400652000000000002352030063007576000003740f6b12, 0x2300000000000024645200540063797600000025001500332300037400000000, 0x3003223000000320022240000322f000032282c0f00000000006352330003, 0x35002500157343000300530023333224720000000000635233, 0x43002523001300037412000000000000250015740064003300543423220024, 0x535213002333002500032b007a36247600000000000026551533, 0x3006200522322002400130500322d00001300030032282c00000300520000, 0x230372006200320022007300520013057d0000005222787c0047000000000033, 0x52000032002200000003005222741d000000130003240032720000000000, 0x520300000063522d241200001300030032003400000000230013220024050072, 0x5463005352130000000000646333001352270000000000002515000554630053, 0x6323520043330035002e2c000000000033297c3c1d390000000000350015, 0x630053520300000013000352540000523d00000000005463522300000000, 0x535200432c2300000000005352004325001500332308000000630053521300, 0x7e68004800380008580000130003777c007472000000000000007400646333, 0x2500051532002263030000130003000000000023320043000300540055, 0x7e435400000022130000003223001300220000226400000570620000225700, 0x3400536200521500737e006e6300000000002223003600260016060066620052, 0x7400000052227f007e7700000000330013322300220000000000002332002200, 0x62320022005200135e005a001800000000000043220025523400530033230013, 0x6007e7c00000000221500747300000000005222002573291d1b000000000033, 0x235222003200240064631300736d0018006a005a007d1d00560016, 0x2200000000])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_200_60 : (checkPacked V1_200 VJ_200 8 128 255 255 254 0x50000000002010001 0x10001000109080001000100000602 (.mk 0 0 [0x320022122404000000000422120000000000322404002212525f0000054253, 0x34220000000000523200220036000800470054006600261612000000006252, 0x52228000000063237d1600170000122629740400000000350025150005, 0x22001200002200120000004232002200120052005e7000306000767900060d, 0x634e004734000000000025001500053423320022005200000032002200126200, 0x321600002200127d000000520032000000000052004200120032622a00225c00, 0x3a002600353600000000322200427220340000000073006372005200420022, 0x322200127e060d1600170000005400620052001512767900000000120032003d, 0x2300243200220054731200720052004262006300000052004200, 0x320022126a0000125a0000000000223200520042001200630054100007727e78, 0x52004272001265000000220000000032520022126339003300000000720062, 0x63006800000000006323320022003362800066560000000000002322003262, 0x66800260066160000120000220012000800076e000000725200220000002262, 0x5662080000000000220032720056766a2000000000003272007a006d09002c00, 0x622200120067006c007a000768007500780066006e005a5e6a00000023002600, 0x237200226616000000000023322224002c001200000000000072005200420032, 0x2473620063000000000000000034242332002200547300636264055556000000, 0x7a00750000000062320022005400333f00350000000000000000343200222364, 0x700526200777a0072330000000000003422002362007224000e006d73006300, 0x25240035233d3400000000000000003432002200747378006800260056007d, 0x24233200220052003874005f4f00475600000073006300226254000000, 0x222474002f2300790000620000000000006225233200525874006966000000, 0x320000220000000000006372320062002200732564004500000062003252, 0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_200_61 : (checkPacked V1_200 VJ_200 8 128 255 255 254 0x10000000002210001 0x100010001090c0001000100000602 (.mk 0 0 [0x120037002d005534240000000000000034000473130003220023620063240f06, 0x3300000000005342005422001300250012003264002300000000030062322200, 0x1270643456002f002a260000000000006263321200220013000300525300, 0x330012003a004800570073000000005200324200220012005e006d5300720074, 0x136f0000000012130003003222002300000000000022030013720062005242, 0x3300520012000000000342220032001200000000032223001234540000230022, 0x3300035234000400352400250015661200000000001300036200324200222300, 0x6224001323320022450000002300130022620355560000000000002332002200, 0x4730063620065000500000062320022745400000000000000347300630004, 0x64033400630004240015001323623200225f000000002362320022000000, 0x5e007d006c0000000000543400240073001323320022003365000000000000, 0x37d0080740000000022135200537f007a00000000130300326200630076, 0x5543400240013000432003323450064520053090057002700036372, 0x2300133200220003000462006353005260001500002275000000000000, 0x3800374000000000005434006300530022720052323000252b07031b00000000, 0x3505000000000053320033001505240042000000002300220036420032003b00, 0x6556000000537200520042007366000000000000343322002300324000252b00, 0x6300533300234200522200326200760000000000006300533300232242005272, 0x32222f23000000000052006333004200320053220023720000000000007300, 0x7200624200323300522473222e00000000003400240072423300620052, 0x24330034730000000000004200223332340024003c0040003a00353e00000000, 0x6200320053005222150035390037002e23130e0000000000320072, 0x3000252b770000000000003200256300660005150035390037002e23000022, 0x7300030000000022003227002955007579720000000000003236002800452235, 0x330032030023220000000000000053336200520032220042130023])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_200_62 : (checkPacked V1_200 VJ_200 8 128 255 255 254 0x10000000016010001 0x100010001090c0001000100200602 (.mk 0 0 [0x3823002800000000000033522300031200352400260032002268005d00186d, 0x323c002252585d000000000000000004520022330003122400350032002629, 0x320022253423002400364604000000000000003300032304420012003d00726c, 0x646300530033232200320000623500000000000000006333720003, 0x5400047362002200630072120032003400420003007600260629233800, 0x1200320033003d3a00370000000033000323006200524200325f0000000000, 0x7b0872007a0078000000000000000000746200646300530003232200720442, 0x320022234200120052040006560053730000002300320300620052760080000d, 0x24])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_200_63 : (checkPacked V1_200 VJ_200 8 128 255 255 254 0x10000000006010001 0x100010001090c0001000110200602 (.mk 0 0 [0x2524002337003b00002300033e003d3a000000005223003639003f2f332212, 0x463545223000300243800282d000000000063005352030073, 0x400032f23000000000000030004620052006353260025230000530023005200, 0x3c32003a270005340026002425000000000000000054736200320063523324, 0x24045233000300390026354500000000000072520063000300530045, 0x5332003334000400363500000000000300045300720052320018003634003300, 0x2433003222730403000000000332003533002500000000000000036200520063, 0x6400543423002472000000000000000000540046064500353600260025150005, 0x26060075450035002500051532002242005200767400, 0x72530032343300522200235900000000006463002200530062004223723e0e00, 0x640053720062007332002633220023245400000000000000420064, 0x23003462006e008000307424000f0000000022320033005272000000322300, 0x320022263d060000000000000000003500254200547300630032005333007222, 0x251563724200540062002223323f330000000000001542720062, 0x42230024003c005a000773540000000000003500251500323600267324530000, 0x620052423e0036000000006372006223560000000000006222003200720052, 0x5342006400620054002226732300000000002232003545630000000000637223, 0x54420052002233723224002c207323000000000000000025157400, 0x5442005272007500743300000000057200620075005242005434007f002f0000, 0x5002400])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_200_64 : (checkPacked V1_200 VJ_200 8 128 255 255 254 0x10000000002010881 0x100010001090c0001000104200602 (.mk 0 0 [0x2322003500370025343e55605812000000000000620022122300136300533318, 0x56002606540000000063001323320022003300000000000000730013623300, 0x3322002300727600000000000024730053320022003323001363007200620066, 0x3600250026550000006200522238000000000000000000645324736200520063, 0x226200520000000000000004230013620022006373330072520032650000, 0x80640000000000000000000034245333221300046476007573650070006c6800, 0x7473620072550035002500000023320022003366000000000062002277007976, 0x1505000000000000005452330013003424000463237274007c0000000000, 0x5606007375740058007672000000006342003200620052002800262277130000, 0x322372002622003f3300000000000000246323720062422238000000000000, 0x520042006324])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_200_65 : (checkPacked V1_200 VJ_200 8 128 255 255 254 0x10000000002030801 0x100010001090c0001000104200682 (.mk 0 0 [0x522240340000000000231300723200220026007453005200373f00700f20, 0x13320022003300366400525a5d00000000000000642400047362530052223d00, 0x5274000000000000006424000473001323320022006362760000000000006223, 0x2d280000320022000022000000000000002400047300630013233262002200, 0x5200540400246323720000000000330013007200620052263400360430007d78, 0x5200220462240026006600646d00002277007e7a0000000000003200330013, 0x260074240000000066002663007200560d0000000000000000003300133223, 0x230013333c28002f220000000000000000000473536200520063332236, 0x2d003e0000005200630000000000000463545223001300242a003d3833000052, 0x5300170046360005004534003c2c25002f230000000000522600250074002423, 0x363400733200332c3545000000000000000000540462520063330013003200, 0x6354040024005352003300320000000000000000000004635200537200622613, 0x34000463520053721332003300363500000000000000006205130073, 0x322500053352150035133634003c000000003452005313000400322e00000000, 0x5372])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_200_66 : (checkPacked V1_200 VJ_200 8 128 255 255 254 0x10000000002010801 0x100010001090c0001000104220682 (.mk 0 0 [0x2500155323720062001342002400332200323634003e0717, 0x53130000000000000000137200733400320053005626452200353923002a2700, 0x450005722500007200620052302b0000000000006342005262007224003200, 0x150005003323720013220024002f003d003935000000007600742a, 0x5522740054007c72006d640000226e1000000000000062531300233332003400, 0x420032005362227f007e770000220000000000000023534200630062003200, 0x3500733332001500050400740064720022252b0000000000006333002352, 0x7a2c0045350000000000007342006300130062003222003404723000000000, 0x1300624200520032370015000022000000000000004200322200233400337372, 0x2274006500556300725d005c7f7b000000000000000034240004002372630033, 0x32000400237400726222001563006a005a750000000000002400040023, 0x33220013420032625404005300727815005855006e006b000565000000, 0x2257001500000062005200324200000000000000])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_200_67 : (checkPacked V1_200 VJ_200 8 128 255 255 254 0x10000000002010001 0x100010001090c0001000104200e02 (.mk 0 0 [0x23000300220000000000006300130003235212340062002226002e2c1707, 0x3002226240023000000230003007200621200223e2c0047370400, 0x23001300035200223312007200420032620005006500646d7c573c, 0x2400275300001258005a0000002500220027005d333d00003200123e000000, 0x25270056000534002400000000000000640054620052006300132322120025, 0x1200130073004233002300322b22002a2400463600000000220012, 0x7200620032002212007413340073001e3b0027007d00387c563c00, 0x120026740073331e005c005a005500003200223e000000622200120064007300, 0x740400000000120024002d7c00282c0000002212000000000000230003520032, 0x250005725300330013000312002263006200562326340036, 0x7253005403000000000000000000005313220023521233007200322b36247600, 0x136352005333720062322f2c12000000000000120025001500056400526200, 0x22521300333b00293426000000000062005200643374242e0000000000000034, 0x32002300135336340039004500000000000000005372230003006200, 0x25007774222c0000000000000000346300135200533372006232002225002300, 0x334337200000000000000000064034253006234332500237200000062006500, 0x22])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_200_68 : (checkPacked V1_200 VJ_200 8 128 255 255 254 0x10000000004010401 0x10001000109080001000102000200 (.mk 0 0 [0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_200_69 : (checkPacked V1_200 VJ_200 8 128 255 255 254 0x30000000000010401 0x10001000109080001000106000200 (.mk 0 0 [0x620014222400000062006322002300724f00006200320064560e150500002352, 0x76346300537223320000000000240033627300742200000000000034637200, 0x35143d3a000000000000000000007455540065003545006414002500780067, 0x722173b00000000220035637200623e00000000000000630053332200237254, 0x2423007400536372006200000000742300240075720062007300641400, 0x7600555463005372006200000000000000232500640033465463720062000000, 0x5322403b00006332000000000000000000006414002422230033004546004700, 0x2500000000000063005372006224001423002822350000000000637200622400, 0x22000000000000006300532372006224003800333c000072006228002f22002b, 0x630053003372006222000000000063005323720062])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_200_70 : (checkPacked V1_200 VJ_200 8 128 255 255 254 0x10000000008010401 0x100010001090a0001000106000200 (.mk 0 0 [0x2d0030002c2800000000000000240053220023331400747a0075735219004010, 0x3300006200002200000000000063623323222900262a00000000006233232200, 0x5214000052000000002200230072007463540053004300000023002262005268, 0x5003422234300540053737400240064550000003322002300328000757b, 0x1500320600357d780000000000220032003300636500056423000000000000, 0x532300322d00003200222e2a0000000000322443005372006200227e00000022, 0x2f230000003200220033370025007200642400000000003400622200337300, 0x3372006200320022000000000000740062006400342200337300725400530032, 0x432332002200336362740000000000004323320022003363627e7a000000, 0x7200620022680006007465000022000000560006000500765f007f7300000000, 0x320025237473241d000000000032002200342800273c241606000000000023, 0x222f0000330052252300000000530043320033237573000000000000005233, 0x520064006334330000000000355233220000000022001534003605007f1f00, 0x330062320022005300437e00590027246900000024230000000043, 0x3500000043005200333400632200257300000000535200432200250033672364, 0x5273320022005300430033230000000000343322000500537300002200000045, 0x2400])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_200_71 : (checkPacked V1_200 VJ_200 8 128 255 255 254 0x10000000000011401 0x100010001090a000100010e000200 (.mk 0 0 [0x126d640000000000002200236200520012460026001672005574651815130c, 0x700660026622422002557000000720052003222670000002372005200320022, 0x5500537263000022000000000000000053330023720052003200140012002700, 0x3300122200235270006d64000000000000000024001433002352003222001275, 0x2422001200257200747d003d6a0000125b0000000000000000002472147353, 0x2200232b00360026001600000000220023720052140028001200000000, 0x24001432237200222c005b002b256f0000005300620052223d, 0x22000000000073003353620052220063002300727f00002270005b006d64, 0x530043003356236a7300666900000022230043680000000000236225540052, 0x4300332300527200620022000000520032002200000000002400620052320022, 0x327300634300130054005300656e5e007d7c75007e7924140000000000533200, 0x13007200620200123200520000000000000000002352020062003300720022, 0x26250000000000000000001563003300231332002200125300435264000000, 0x2454e00000000130072320022001202350000023a00003200122f3e002d2c29, 0x637252006212005313320022004000470033000000730063003300130012, 0x743d000000000000000000632300534300130033006200521200020000000000, 0x235313007300627b7456020000000000000053130072240052020022260045, 0x2423723200220062006353130052007300677b7466000000000000003322, 0x223400332a7424000000000000343313003200232b2400000000000000, 0x2300007200622f0030])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_200_72 : (checkPacked V1_200 VJ_200 8 128 255 255 254 0x10000000000030403 0x100010001090a000100010e001200 (.mk 0 0 [0x103f005f0058520000527e0040000000630053522e00000053523d002f792313, 0x15546300532800080046002d290000000000000000546300532c004680007b00, 0x53003373002f2300005230002e290060007e79000000000000003500250500, 0x5452244300332300003300520000000000002500057400435200240064, 0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_200_73 : (checkPacked V1_200 VJ_200 8 128 255 255 254 0x20000000000010000000000010403 0x100010001090a000100010e021200 (.mk 0 0 [0x150000000000333200130023630064540600000000001433005313557b000f7f, 0x7478000000000000000000261314005300332300436354320025005505000005, 0x1300430023333800000032236800000014430053001300320f000000533228, 0x6500550035001505002534730043001345320053003323140000, 0x430033230013320024002500150564000000000032232b003424001e0000, 0x3200332300131400437500656600460036000673561000000000, 0x32002353790000000000000026160006153314000575005573130000, 0x6300050054320034244335005323000033003230002f00252b19, 0x32003323002400055500750064540053730000])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_200_74 : (checkPacked V1_200 VJ_200 8 128 255 255 254 0x10000000000010403 0x300010001090a000100010e021200 (.mk 0 0 [0x225200626f005b007e7c000062005200220515007f00757b003f20140f, 0x2300767a00000000003362005222130023000000002200336213002300520000, 0x7f007e73007d7a00000022005362005200000000000022520032332473006300, 0x723302200000000000000000000740054533332002200346424005213005500, 0x5200631443003300133b001727000033001300623619002d23260000000017, 0x1552006214730063430013007400050033350025001700000000, 0x2400735243001314000527003700332308003d3b362c000000520013006200, 0x53141300230035450043335200343a0025242b10000000000000000000, 0x685460520000000000000073521400530013007424232b000013000000000000, 0x24002523002d00267a2a43000000000000006300133253003323004347, 0x32340024630053235814560000000000130063000717002724004600676f0000, 0x6673240000000000052400530033230013734600000000000000250015057400, 0x63324300130053340033002629230000000000150035130023330032006300, 0x532313007300051500757b76660000000025742400000000000000005473, 0x320033230043631700132a00151e006a007d0065007b7a00000000, 0x241432230043006400537300136500770005150075006b000000, 0x2529000000000000000064346200145324002900272a007500257923130000, 0x51462530033327e7a2a00000000000000005332147362006300742b, 0x320033730053142e0000000000000005630053003332740064340043232d0000, 0x247300636233321400250027231e1900000000000000150543, 0x62000000000064620043002400637323000000000024320033142300])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_200_75 : (checkPacked V1_200 VJ_200 8 128 255 255 254 0x10000000000010401 0x100010001090a000100010e001202 (.mk 0 0 [0x1505646200520032220012532400000000520053321200222f103479722313, 0x53140075000000000032005312250e00260008000700000000000000350025, 0x54002422001463005352001200320000000000000000150512002254630062, 0x6379000000000000003400241473533362005200631210290026220000000000, 0x2500053414000052000000000000340024533372005200320014627300006200, 0x537200622400222f000000522227231000000000000000006200520063331200, 0x757322000000000063005372002200627f002d24000000000000433200336300, 0x7300000000003300326200647339005328002f002e2300000000000052240500, 0x620052006400057322000000000052220043003300720064003236])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_200_76 : (checkPacked V1_200 VJ_200 8 128 255 255 254 0x30000000000010001 0x10001000109080001000102000600 (.mk 0 0 [0x4006200633322002300724f000000637200620064561e150500002352, 0x7224320000000024330023220000000000000006347200620004330023222400, 0x623a00373400000000000000006453342300040063003300250055007000296b, 0x34722332000000000000000000007400042322002453640063005500706b7200, 0x23000000000000000045003500250400264600380076007500647400540036, 0x4500350038007600540007280037240025000062364620004f001f2900263322, 0x726300530064006200000000006300530062])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_200_77 : (checkPacked V1_200 VJ_200 8 128 255 255 254 0x20000000000010000000001010001 0x100010001090a0001000102000600 (.mk 0 0 [0x40032006323242b0015002e7b00000023327e7a0080007c2a1043, 0x27000000000000000045056300153264006535007424232b00000032000032, 0x14000473330016260036323d7a000500740034240d002d1d, 0x40013037500545300140806640000000023001332246b707b000f7f00000000, 0x2a00000000001300036900585600000000000000000000150005340024233200, 0x3200630003002434530033230000000000003300030014230400736307007456, 0x7556000000000023001707000400276a2a7800801000000000000000000473, 0x532332002500550073782a1e0000000000003223001300535566004600360006, 0x25743400040053321400242300730003130000000000140004, 0x23560058003868320000000024322300540014535f00550073, 0x3200350073145b000000000000003500150534140300040013326b232b, 0x334001400633200130004530033004500742435000000001300035332003330, 0x400053300340073750015001432003a00383d1d2a0074000000000000000500, 0x534001400040000000000000000000000534500350325])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_200_78 : (checkPacked V1_200 VJ_200 8 128 255 255 254 0x50000000001010001 0x300010001090a0001000102000600 (.mk 0 0 [0x227d002d0000231c00002315000000230062227e000073006300532e2a7a10, 0x23000000000000000014042273006345620052006500646d005900581e005300, 0x526900000000330462005200642e2a737b0000000014220000000073335200, 0x740005003300000000332200140d002d2b000000000033002322001454620064, 0x2514630004230034005a00585d00050024005300337400000000140400, 0x53000000000000000022555663005300330076540462005200750064000000, 0x2200230462730063])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_200_79 : (checkPacked V1_200 VJ_200 8 128 255 255 254 0x10000000001018001 0x300010001090e0001000102000600 (.mk 0 0 [0x453620052750000000000000035002500052263330003230013620052807b15, 0x36300640007000500660052566a006800280058000000000000340014322400, 0x24001400530300737e7a00002200000000000000730053320022003323001300, 0x4530362005200636700680028005800071c000000000013522200, 0x645400000000001332002200340045007424000400230063036e1e0000227d00, 0x52040073332200240000000000000024230003000433005363001362005200, 0x523200220053230000000000040022245362005203003305008000000000, 0x62005203220000])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_200_80 : (checkPacked V1_200 VJ_200 8 128 255 255 254 0x10000000001010001 0x300010001090e0001000102008600 (.mk 0 0 [0x620052140053320022230003002400730400797b0074132a7a1e, 0x2332002200343a007900350d0000000014043200222d000022003300232e00, 0x635200533200222300247e000000220024000454006600530037005576000000, 0x22003300245400002273000000140004530073006359000000000000001404, 0x2200000063005352000400620003000052000000000000341400046200525332, 0x330023522265000000001400043300232225031c757b000000230003, 0x220000000000521400046457003545000e0000226c005c000000225300527e, 0x231300030033635222652b000000000000220014543300342300246300, 0x300623200223b000000000000000300622200323f0018081d005b7a30000000, 0x35000500000000000000000014000453620052130324170055001532000000, 0x34001333220024181d7a7f0000000000000400236352005300620003333a0065, 0x590058000000005300136200520064140057007e005800760015056000000000, 0x14000433220023001303620063003254530052006800286d00, 0x7465150000000000000000240014000463005333220023001303006200320000, 0x24140074000400136400620000000000230004000373001300525f00796400, 0x24740000000000230022040300135200537e00000000000000533200220323, 0x3005205656e0000227600000000003400733300132200140004005355, 0x6300620078000022000000000000221300030554003400245200530062])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_200_81 : (checkPacked V1_200 VJ_200 8 128 255 255 254 0x10000000000050005 0x100010001090a0001000103000600 (.mk 0 0 [0x6422620072370027003a003800555334002d240000000400220062521707, 0x400526400545300720032000000005400140004536200520002002200000000, 0x642262370027005500725334002d240000000000002502001500051400, 0x2001500740005005264005453007200320000000000045362005202000000, 0x620025])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_200_82 : (checkPacked V1_200 VJ_200 8 128 255 255 254 0x10000000000050003 0x100010001090a0001000103000604 (.mk 0 0 [0x6300720032302b00000000001500050074003433002325002200545200120717, 0x127e7c00000015000500743300340022250000006400540022620052001200, 0x53522300671200000023003200740004007314720000230072005200327d00, 0x433002300220000000022140800000000000573006352640074003400000063, 0x6300535223002214002f003a000600470038163e7b007200320000000052, 0x622800380034330072003200001223003f3d0030002d2b100000005200000000, 0x630053125200622433002300720032000052000000000022001252005300, 0x622300333b2200000000001200150504007423007200322d7b002e2c00000000, 0x6200630072040052320012050074790040003a3e23000000000400, 0x270074003400000000005214007200533200120035000000005352127a007e, 0x12050022006b00622300000000000063125200530062007a0075006a005a2a33, 0x6400546200520012530072003200220004342300000000000063005352, 0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_200_83 : (checkPacked V1_200 VJ_200 8 128 255 255 254 0x10000000000050001 0x100010001090a0001000103000606 (.mk 0 0 [0x5334002200002224000000000000243223720022002653005608005f000f6f1f, 0x2400360026220023007278465d5f0000000000000065003215044500140005, 0x72007e00790074805700000000000035001424220032002300386636000000, 0x23240046003a3d00006238002e002d2a003f32000000000022006333002362, 0x250015007400143472006200000000000004730063621500350005007433, 0x350025001522056400140004730063620072003e002d004624003400000000, 0x236200521522002408000f007e007d0d0073007200000000000000, 0x222308180000000000000000240014000422345300330023006200526d006c63, 0x226300235800005200222d000000003253720062307a28000022000062003200, 0x5233140074246300235700002279000033730000000024001400040033, 0x63147e7a2200000000053400041400222d002e2a0000620052002200000000, 0x620004230033003d003a343e0000000004522326000000000053330023620052, 0x514003d0004343f0000321e001d0040003a3e002f2300005200000000001400, 0x45007400003200000063005232005300000000000000523200537200621500, 0x4600323600002326002e2a780000005200042200000000005333005262006426, 0x5362730025005200002200000000000024001463005372520062002200042300, 0x24001423520032002200736200630053767a0000000000000000343364001424, 0x730062660000227e0000001400220033002300540074630062580000000000, 0x462732200230074007200520000000004002200244500640053005263, 0x3400145232236424630000])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_200_84 : (checkPacked V1_200 VJ_200 8 128 255 255 254 0x10000000000010801 0x100010001090a0001000103040600 (.mk 0 0 [0x7e007c00760052567a0070006c6800000000000022736300620076667f5820, 0x7522362900262a007c0000000000000000240014000473630033237200220062, 0x63320022430033235d0918080000520000000000000052140079730069004600, 0x2300223700260025000000002373001400533339000000000000736200, 0x227f730070006c68000000006352005300430062000072006200227f735800, 0x62002200000000002400533200430033237200620022007e00520000720062, 0x620052160025230000000000001400730053003464246323750080007c000072, 0x220005007700460006140000000000247300530072320022004363003300, 0x2268140000000000000024004372002200740014732300636564006217070000, 0x220024730072570000000000002473430033322300520022676a000000237200, 0x522300222674371f0000000073620000000000007443006300536200520064, 0x64436200520063733424003322002e0048233c000000000062, 0x34635200533200220043003300620075002523747324000000, 0x750000227f7b00000000002300620022006300537300666a00757b58280000, 0x55003500241433230043457200520074540064001505002200256a, 0x620052324333003a001500143726002e2a00003200220000000000, 0x6300226200640005007254330043003200462300240600005235003a002d3600, 0x24003214720062002200046300523323000000005200632233000000000000, 0x73003322350000000063005362005200732215000000000000])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_200_85 : (checkPacked V1_200 VJ_200 8 128 255 255 254 0x50000000000010001 0x100010001090a0001000103040e00 (.mk 0 0 [0x2916002600000000220024060005005200661600262000006200222e09000253, 0x72006200522432001400120400222f73230200000000000022000414, 0x5432001234002400220014040072006206005800750052562800767900781000, 0x620052002200122b0025004838000024000400327f14000000000000000000, 0x150005006452386d080000002200120400640006002500520000000024000472, 0x6a00780000120000000074006422002462001200540052006800150000002500, 0x140400220f000000000000006200522432002200750054006d0d680070006e, 0x32002218201f00000000620052320014006300120400222f0000000052120062, 0x52140016000500720032060000220024000400320000007200620052, 0x400335200623500150005007432001200370077300000120f73006300, 0x3500255452006222150005043300122400463620060000, 0x54220012520062243300340072001404003200000000223300520012, 0x740064005400343200226224730014003700767928002e332000000000, 0x3200220025233600352a002629004838000000226200040006003500000000, 0x4003d3a002f002e230e00000000003423002200275600522600060000000000, 0x52220024001404730062006300000000000052007300742500453400240014, 0x522200323f00000000007432002200340014000473622e330000000000003433, 0x2400220000000000002500050054007300046222002415343e00000000246200, 0x2900480058233404000000000000000035540432736200450015000500340074, 0x63520055542217000537006435007400450047003e00363900000000220025, 0x35000574657b0077620000237573000000006323620022005200000000000000, 0x2414720022007400775700696523000022000000000023320022004500, 0x22521400320034382300280000000000340062222423181d0000327d00000000, 0x25001500056400546300])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_200_86 : (checkPacked V1_200 VJ_200 8 128 255 255 254 0x10000000014010001 0x100010001090e0001000103040e00 (.mk 0 0 [0x23d340000000000000000532372006200025200323422000424350805031c, 0x52230046002645002e2700000247570000007200622237000000530072006222, 0x33002362220002740072000000322200020000000000000062220002, 0x625222000240003d340000000000002400046372006200025200320053223300, 0x200000000000074720002232200242d3a0000025b00000000000053237200, 0x52003200226d000000722300220002000000000072006223220400780048, 0x5c007b753a00002240005b003d3400000000240004720052002253006300623f, 0x72006200523200220074000817000000000000006352005322002300727c6c00, 0x5623003639000000000063235222380000000063620053220023005200000000, 0x530033005534003523002625740400002200000000000000523300222673003e, 0x556e5e007d7c75007e79000000000000003200220003006545000200050073, 0x53522302006276000000330003230052007200000000006362006400530065, 0x246d000000000000005434002463230003530062005200000000000064005463, 0x25470023003752003240005a2b2400265d0000000000125200320045640055, 0x5200322200125400530374000000000000000000005312003303006222, 0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_200_87 : (checkPacked V1_200 VJ_200 8 128 255 255 254 0x10000000004010003 0x100010001090e0001000113040e00 (.mk 0 0 [0x2e00000000000063000347006b005b005852003b790030002529003e002d2412, 0x720300000063520000000015000500255300545200750035007403002f003d00, 0x5333220023000000000000002500051500047400370024003800760036343223, 0x2310000000000000000000350052007524002515000564003400045473006300, 0x2400353873000000000000630022520062337a0076792800200048002f002e, 0x5248470000222c00002227230000000000247333220000000000005233220032, 0x24733322000000320000000000635200623332002200340017070000, 0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_200_88 : (checkPacked V1_200 VJ_200 8 128 255 255 254 0x10000000004010001 0x100010001090e0001000113040e02 (.mk 0 0 [0x251500050324000000000000527303007424332b20001f29001800232f2212, 0x2400000000046300623300031f002d2800000000000000003400040035330016, 0x25150005630053005254043300237800000000330023030062350025006358, 0x2523003536200000003433005200000000450004230073330053000000000000, 0x40062006454330003003d3623290000000000006200520063007534, 0x5200000000000000000463460056245233003d003b4700373f002e230000, 0x5272006232000000000000725233000300323f2c001505232b006f10041f00, 0x32000500267400640054340024232a0000005200630053320000000000530033, 0x333e0045002f002e002d232a0000000054620032006352005300000000000052, 0x3300035200320054782364706200000000000000000000520353320025342400, 0x250005540034002300322400040374007600737f000000000000000463, 0x2574240000000000002553005434002400330068230003730074046600000000, 0x740e007b7a000000000000002453320033230003005274730079765600000000, 0x52000353005400770500750000000000000000520032647300637900050400, 0x73520053003332632e2a23000000000000000025001500320400247473006323, 0x57434720004005352003335002500646324002f0000000000003400040300, 0x2900000000000000000304005500330063326400050054253400000000000000, 0x34330032720004542273000000000000000072320403006400536300692b0025, 0x27000736004600260052750055003500252400056400, 0x3223290000227c00000000000000233200226245007464345860207972, 0x3200220053620052060068007b000000000000046200225300523223, 0x32230062220004630053000000000000003223005222005500150556040075, 0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_200_89 : (checkPacked V1_200 VJ_200 8 128 255 255 254 0x10000000000010003 0x100010001090e0001000107040e00 (.mk 0 0 [0x7d007e7c0000522d002e2c080000000000230004006353647900570055160612, 0x40053526400740034030000000000046300535203230000230052, 0x7e002e007d002d7c2c00000000530052002303240000000400730300230052, 0x800000000000000630452005303000000000000150005740064005404036323, 0x74003403000000000000540004630053520300243423007e007d7c002e002d2c, 0x7d007e7c0000522d002e2c000000230300520000520000000000040053526400, 0x5463045200530300000000005400046300535203230000230052, 0x14040005006500150055450064330000032f2372000000730003230000230052, 0x34000453032400140025003f0078003600480008180040320000000000322400, 0x383d330000323400740000000004634700740000005300043400030000000000, 0x152500541700002210000022757e7a00000000000053003200730300363900, 0x63236232002200525a5d76000000000022055500740400000000230300220053, 0x6400546f0000000000001400042203330053526a6d0000000000001403000400, 0x1453620052030000000000000473540053634500640058006500560000, 0x3236200520415000000522220100000000000000463000352147300740000, 0x23002400252b00000000000063003233000323620052041c0000000000006333, 0x2256006a00656d005a5d00247400000000000000000014635204330003220073, 0x25000000002204007c2a00757b0008181400000000220053005200550000, 0x1623003278005806000000000000000035050025001522632300036200523304, 0x220023036400636e005800002200000000000000240052633300032b3a002500, 0x222800073300345403000000522218007f000000000000000000247352005333, 0x22006200546400630500000000005233220032002700582300000000000052, 0x42333220000230003005200321d0000003300620052222e002d2a0000, 0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_200_90 : (checkPacked V1_200 VJ_200 8 128 255 255 254 0x10000000000010001 0x100010001090e0001000107040e02 (.mk 0 0 [0x53003d003b34004622003700000033000300720062005232203f7a0073302b, 0x6462005253005403003300320400000000000014000433000363520062, 0x720014007300363300343d7c00740015005500780048003828250000000000, 0x522218757b00000000000000000000005462003200635200223500050403, 0xe003b0018087f00000000000032002200353300343d003b2c0005002e2a00, 0x5200052255237400000000000000005352006203220004230032360028001f, 0x55473000314005300040062556300640000000000040033000362, 0x4334514730000000000000003220032360026001606002800180814232d0000, 0x14230048002838000000000072006232002265143b4000000000000000620052, 0x32003714231800000000000062005204220035140300000000003563006454, 0x34141633003200000000000000000054633300037200620022000452005357, 0x2204620023007200633300462400450000000000002226005200360006, 0x8000700000000000000000052045334030024003300632364006c6e72000000, 0x643354001463005372006232732f7b00000000000322622300, 0x622200730072006400055423002400031533390000223c003a003500373e00, 0x22000000000000000004])).1 = true := by decide +kernel
private theorem cert_200 : NodeRefuted V1_200 VJ_200 IR_200 IB_200 :=
  (branchNode_ok (R := IR_200) (B := IB_200) (R1 := 0x1010000000000010001) (B1 := 0x10001000101000001000100000000) ⟨4, by decide⟩ ⟨8, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x1010000000000010001) (B := 0x10001000100000001000100000000) (R1 := 0x1010000000000010801) (B1 := 0x10001000100000001000100000800) ⟨0, by decide⟩ ⟨11, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x1010000000000010801) (B := 0x10001000100000001000100000000) (R1 := 0x1010000000008010801) (B1 := 0x10001000100000001000108000000) ⟨1, by decide⟩ ⟨11, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_200_0) (branchNode_ok (R := 0x1010000000000010801) (B := 0x10001000100000001000108000000) (R1 := 0x1090000000000010801) (B1 := 0x10001000100080001000108000000) ⟨4, by decide⟩ ⟨3, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_200_1) (branchNode_ok (R := 0x1010000000000010801) (B := 0x10001000100080001000108000000) (R1 := 0x1010000000004010801) (B1 := 0x1000100010008000100010c000000) ⟨1, by decide⟩ ⟨10, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_200_2) (branchNode_ok (R := 0x1010000000000010801) (B := 0x1000100010008000100010c000000) (R1 := 0x1110000000000010801) (B1 := 0x1000100010018000100010c000000) ⟨4, by decide⟩ ⟨4, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_200_3) (branchNode_ok (R := 0x1010000000000010801) (B := 0x1000100010018000100010c000000) (R1 := 0x1010000000000010881) (B1 := 0x1000100010018000100010c000080) ⟨0, by decide⟩ ⟨7, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_200_4) (leafNode_ok raw_200_5)))))) (branchNode_ok (R := 0x1010000000000010001) (B := 0x10001000100000001000100000800) (R1 := 0x1090000000000010001) (B1 := 0x10001000100080001000100000800) ⟨4, by decide⟩ ⟨3, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_200_6) (branchNode_ok (R := 0x1010000000000010001) (B := 0x10001000100080001000100000800) (R1 := 0x1010000000002010001) (B1 := 0x10001000100080001000102000800) ⟨1, by decide⟩ ⟨9, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x1010000000002010001) (B := 0x10001000100080001000100000800) (R1 := 0x1010000000002410001) (B1 := 0x10001000100080001000100400800) ⟨1, by decide⟩ ⟨6, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_200_7) (branchNode_ok (R := 0x1010000000002010001) (B := 0x10001000100080001000100400800) (R1 := 0x1010000000002010005) (B1 := 0x10001000100080001000100400804) ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_200_8) (leafNode_ok raw_200_9))) (branchNode_ok (R := 0x1010000000000010001) (B := 0x10001000100080001000102000800) (R1 := 0x1010000000000050001) (B1 := 0x10001000100080001000102040800) ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x1010000000000050001) (B := 0x10001000100080001000102000800) (R1 := 0x1010000000000050005) (B1 := 0x10001000100080001000102000804) ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_200_10) (leafNode_ok raw_200_11)) (branchNode_ok (R := 0x1010000000000010001) (B := 0x10001000100080001000102040800) (R1 := 0x1010000000000010401) (B1 := 0x10001000100080001000102040c00) ⟨0, by decide⟩ ⟨10, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_200_12) (branchNode_ok (R := 0x1010000000000010001) (B := 0x10001000100080001000102040c00) (R1 := 0x1050000000000010001) (B1 := 0x100010001000c0001000102040c00) ⟨4, by decide⟩ ⟨2, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_200_13) (branchNode_ok (R := 0x1010000000000010001) (B := 0x100010001000c0001000102040c00) (R1 := 0x1110000000000010001) (B1 := 0x100010001001c0001000102040c00) ⟨4, by decide⟩ ⟨4, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_200_14) (branchNode_ok (R := 0x1010000000000010001) (B := 0x100010001001c0001000102040c00) (R1 := 0x1010000000008010001) (B1 := 0x100010001001c000100010a040c00) ⟨1, by decide⟩ ⟨11, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x1010000000008010001) (B := 0x100010001001c0001000102040c00) (R1 := 0x1010000000008810001) (B1 := 0x100010001001c0001000102840c00) ⟨1, by decide⟩ ⟨7, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_200_15) (leafNode_ok raw_200_16)) (leafNode_ok raw_200_17))))))))) (branchNode_ok (R := 0x10000000000010001) (B := 0x10001000101000001000100000000) (R1 := 0x8010000000000010001) (B1 := 0x10001000109000001000100000000) ⟨4, by decide⟩ ⟨11, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x8010000000000010001) (B := 0x10001000101000001000100000000) (R1 := 0x8010000000000010401) (B1 := 0x10001000101000001000100000400) ⟨0, by decide⟩ ⟨10, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x8010000000000010401) (B := 0x10001000101000001000100000000) (R1 := 0x8010000000002010401) (B1 := 0x10001000101000001000102000000) ⟨1, by decide⟩ ⟨9, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_200_18) (branchNode_ok (R := 0x8010000000000010401) (B := 0x10001000101000001000102000000) (R1 := 0x8010000000004010401) (B1 := 0x10001000101000001000106000000) ⟨1, by decide⟩ ⟨10, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_200_19) (branchNode_ok (R := 0x8010000000000010401) (B := 0x10001000101000001000106000000) (R1 := 0x8010000000000090401) (B1 := 0x10001000101000001000106080000) ⟨1, by decide⟩ ⟨3, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_200_20) (leafNode_ok raw_200_21)))) (branchNode_ok (R := 0x8010000000000010001) (B := 0x10001000101000001000100000400) (R1 := 0x8010000000004010001) (B1 := 0x10001000101000001000104000400) ⟨1, by decide⟩ ⟨10, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x8010000000004010001) (B := 0x10001000101000001000100000400) (R1 := 0x8010000000004010201) (B1 := 0x10001000101000001000100000600) ⟨0, by decide⟩ ⟨9, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_200_22) (branchNode_ok (R := 0x8010000000004010001) (B := 0x10001000101000001000100000600) (R1 := 0x8010000000004010009) (B1 := 0x10001000101000001000100000608) ⟨0, by decide⟩ ⟨3, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_200_23) (leafNode_ok raw_200_24))) (branchNode_ok (R := 0x8010000000000010001) (B := 0x10001000101000001000104000400) (R1 := 0x8090000000000010001) (B1 := 0x10001000101080001000104000400) ⟨4, by decide⟩ ⟨3, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_200_25) (branchNode_ok (R := 0x8010000000000010001) (B := 0x10001000101080001000104000400) (R1 := 0x8810000000000010001) (B1 := 0x10001000101880001000104000400) ⟨4, by decide⟩ ⟨7, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_200_26) (branchNode_ok (R := 0x8010000000000010001) (B := 0x10001000101880001000104000400) (R1 := 0x8010000000000010101) (B1 := 0x10001000101880001000104000500) ⟨0, by decide⟩ ⟨8, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x8010000000000010101) (B := 0x10001000101880001000104000400) (R1 := 0x8010000000001010101) (B1 := 0x10001000101880001000105000400) ⟨1, by decide⟩ ⟨8, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_200_27) (branchNode_ok (R := 0x8010000000000010101) (B := 0x10001000101880001000105000400) (R1 := 0x8010000000000010111) (B1 := 0x10001000101880001000105000410) ⟨0, by decide⟩ ⟨4, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_200_28) (leafNode_ok raw_200_29))) (branchNode_ok (R := 0x8010000000000010001) (B := 0x10001000101880001000104000500) (R1 := 0x8010000000002010001) (B1 := 0x10001000101880001000106000500) ⟨1, by decide⟩ ⟨9, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_200_30) (branchNode_ok (R := 0x8010000000000010001) (B := 0x10001000101880001000106000500) (R1 := 0x8010000000000030001) (B1 := 0x10001000101880001000106020500) ⟨1, by decide⟩ ⟨1, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_200_31) (branchNode_ok (R := 0x8010000000000010001) (B := 0x10001000101880001000106020500) (R1 := 0x8010000000000010201) (B1 := 0x10001000101880001000106020700) ⟨0, by decide⟩ ⟨9, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x8010000000000010201) (B := 0x10001000101880001000106020500) (R1 := 0x8010000000000010221) (B1 := 0x10001000101880001000106020520) ⟨0, by decide⟩ ⟨5, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_200_32) (leafNode_ok raw_200_33)) (leafNode_ok raw_200_34))))))))) (branchNode_ok (R := 0x10000000000010001) (B := 0x10001000109000001000100000000) (R1 := 0x90000000000010001) (B1 := 0x10001000109080001000100000000) ⟨4, by decide⟩ ⟨3, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x90000000000010001) (B := 0x10001000109000001000100000000) (R1 := 0x800090000000000010001) (B1 := 0x10001000909000001000100000000) ⟨5, by decide⟩ ⟨3, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_200_35) (branchNode_ok (R := 0x90000000000010001) (B := 0x10001000909000001000100000000) (R1 := 0x90000000000010003) (B1 := 0x10001000909000001000100000002) ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_200_36) (branchNode_ok (R := 0x90000000000010001) (B := 0x10001000909000001000100000002) (R1 := 0xd0000000000010001) (B1 := 0x10001000909040001000100000002) ⟨4, by decide⟩ ⟨2, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_200_37) (branchNode_ok (R := 0x90000000000010001) (B := 0x10001000909040001000100000002) (R1 := 0x90000000008010001) (B1 := 0x10001000909040001000108000002) ⟨1, by decide⟩ ⟨11, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_200_38) (branchNode_ok (R := 0x90000000000010001) (B := 0x10001000909040001000108000002) (R1 := 0x90000000000010201) (B1 := 0x10001000909040001000108000202) ⟨0, by decide⟩ ⟨9, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_200_39) (branchNode_ok (R := 0x90000000000010001) (B := 0x10001000909040001000108000202) (R1 := 0x90000000001010001) (B1 := 0x10001000909040001000109000202) ⟨1, by decide⟩ ⟨8, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_200_40) (branchNode_ok (R := 0x90000000000010001) (B := 0x10001000909040001000109000202) (R1 := 0x90000000000010101) (B1 := 0x10001000909040001000109000302) ⟨0, by decide⟩ ⟨8, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x90000000000010101) (B := 0x10001000909040001000109000202) (R1 := 0x90008000000010101) (B1 := 0x10001000909040009000109000202) ⟨3, by decide⟩ ⟨3, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_200_41) (leafNode_ok raw_200_42)) (leafNode_ok raw_200_43)))))))) (branchNode_ok (R := 0x10000000000010001) (B := 0x10001000109080001000100000000) (R1 := 0x10000000000010201) (B1 := 0x10001000109080001000100000200) ⟨0, by decide⟩ ⟨9, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x10000000000010201) (B := 0x10001000109080001000100000000) (R1 := 0x10000000002010201) (B1 := 0x10001000109080001000102000000) ⟨1, by decide⟩ ⟨9, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_200_44) (branchNode_ok (R := 0x10000000000010201) (B := 0x10001000109080001000102000000) (R1 := 0x10000000004010201) (B1 := 0x10001000109080001000106000000) ⟨1, by decide⟩ ⟨10, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_200_45) (branchNode_ok (R := 0x10000000000010201) (B := 0x10001000109080001000106000000) (R1 := 0x10000000000030201) (B1 := 0x10001000109080001000106020000) ⟨1, by decide⟩ ⟨1, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x10000000000030201) (B := 0x10001000109080001000106000000) (R1 := 0x10000000000030241) (B1 := 0x10001000109080001000106000040) ⟨0, by decide⟩ ⟨6, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_200_46) (leafNode_ok raw_200_47)) (branchNode_ok (R := 0x10000000000010201) (B := 0x10001000109080001000106020000) (R1 := 0x50000000000010201) (B1 := 0x100010001090c0001000106020000) ⟨4, by decide⟩ ⟨2, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_200_48) (branchNode_ok (R := 0x10000000000010201) (B := 0x100010001090c0001000106020000) (R1 := 0x10000000000010221) (B1 := 0x100010001090c0001000106020020) ⟨0, by decide⟩ ⟨5, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x10000000000010221) (B := 0x100010001090c0001000106020000) (R1 := 0x10000000000210221) (B1 := 0x100010001090c0001000106220000) ⟨1, by decide⟩ ⟨5, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_200_49) (branchNode_ok (R := 0x10000000000010221) (B := 0x100010001090c0001000106220000) (R1 := 0x2000010000000000010221) (B1 := 0x100010021090c0001000106220000) ⟨5, by decide⟩ ⟨5, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_200_50) (leafNode_ok raw_200_51))) (branchNode_ok (R := 0x10000000000010201) (B := 0x100010001090c0001000106020020) (R1 := 0x10000000000010601) (B1 := 0x100010001090c0001000106020420) ⟨0, by decide⟩ ⟨10, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x10000000000010601) (B := 0x100010001090c0001000106020020) (R1 := 0x10000000000011601) (B1 := 0x100010001090c0001000106021020) ⟨0, by decide⟩ ⟨12, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_200_52) (branchNode_ok (R := 0x10000000000010601) (B := 0x100010001090c0001000106021020) (R1 := 0x10000000000010603) (B1 := 0x100010001090c0001000106021022) ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_200_53) (leafNode_ok raw_200_54))) (branchNode_ok (R := 0x10000000000010201) (B := 0x100010001090c0001000106020420) (R1 := 0x10000000008010201) (B1 := 0x100010001090c000100010e020420) ⟨1, by decide⟩ ⟨11, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x10000000008010201) (B := 0x100010001090c0001000106020420) (R1 := 0x10000000008810201) (B1 := 0x100010001090c0001000106820420) ⟨1, by decide⟩ ⟨7, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_200_55) (leafNode_ok raw_200_56)) (leafNode_ok raw_200_57)))))))) (branchNode_ok (R := 0x10000000000010001) (B := 0x10001000109080001000100000200) (R1 := 0x10000000002010001) (B1 := 0x10001000109080001000102000200) ⟨1, by decide⟩ ⟨9, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x10000000002010001) (B := 0x10001000109080001000100000200) (R1 := 0x10000000002010401) (B1 := 0x10001000109080001000100000600) ⟨0, by decide⟩ ⟨10, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_200_58) (branchNode_ok (R := 0x10000000002010001) (B := 0x10001000109080001000100000600) (R1 := 0x10000000002010003) (B1 := 0x10001000109080001000100000602) ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_200_59) (branchNode_ok (R := 0x10000000002010001) (B := 0x10001000109080001000100000602) (R1 := 0x50000000002010001) (B1 := 0x100010001090c0001000100000602) ⟨4, by decide⟩ ⟨2, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_200_60) (branchNode_ok (R := 0x10000000002010001) (B := 0x100010001090c0001000100000602) (R1 := 0x10000000002210001) (B1 := 0x100010001090c0001000100200602) ⟨1, by decide⟩ ⟨5, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_200_61) (branchNode_ok (R := 0x10000000002010001) (B := 0x100010001090c0001000100200602) (R1 := 0x10000000006010001) (B1 := 0x100010001090c0001000104200602) ⟨1, by decide⟩ ⟨10, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x10000000006010001) (B := 0x100010001090c0001000100200602) (R1 := 0x10000000016010001) (B1 := 0x100010001090c0001000110200602) ⟨1, by decide⟩ ⟨12, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_200_62) (leafNode_ok raw_200_63)) (branchNode_ok (R := 0x10000000002010001) (B := 0x100010001090c0001000104200602) (R1 := 0x10000000002010801) (B1 := 0x100010001090c0001000104200e02) ⟨0, by decide⟩ ⟨11, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x10000000002010801) (B := 0x100010001090c0001000104200602) (R1 := 0x10000000002010881) (B1 := 0x100010001090c0001000104200682) ⟨0, by decide⟩ ⟨7, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_200_64) (branchNode_ok (R := 0x10000000002010801) (B := 0x100010001090c0001000104200682) (R1 := 0x10000000002030801) (B1 := 0x100010001090c0001000104220682) ⟨1, by decide⟩ ⟨1, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_200_65) (leafNode_ok raw_200_66))) (leafNode_ok raw_200_67))))))) (branchNode_ok (R := 0x10000000000010001) (B := 0x10001000109080001000102000200) (R1 := 0x10000000000010401) (B1 := 0x10001000109080001000102000600) ⟨0, by decide⟩ ⟨10, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x10000000000010401) (B := 0x10001000109080001000102000200) (R1 := 0x10000000004010401) (B1 := 0x10001000109080001000106000200) ⟨1, by decide⟩ ⟨10, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_200_68) (branchNode_ok (R := 0x10000000000010401) (B := 0x10001000109080001000106000200) (R1 := 0x30000000000010401) (B1 := 0x100010001090a0001000106000200) ⟨4, by decide⟩ ⟨1, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_200_69) (branchNode_ok (R := 0x10000000000010401) (B := 0x100010001090a0001000106000200) (R1 := 0x10000000008010401) (B1 := 0x100010001090a000100010e000200) ⟨1, by decide⟩ ⟨11, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_200_70) (branchNode_ok (R := 0x10000000000010401) (B := 0x100010001090a000100010e000200) (R1 := 0x10000000000011401) (B1 := 0x100010001090a000100010e001200) ⟨0, by decide⟩ ⟨12, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_200_71) (branchNode_ok (R := 0x10000000000010401) (B := 0x100010001090a000100010e001200) (R1 := 0x10000000000010403) (B1 := 0x100010001090a000100010e001202) ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x10000000000010403) (B := 0x100010001090a000100010e001200) (R1 := 0x10000000000030403) (B1 := 0x100010001090a000100010e021200) ⟨1, by decide⟩ ⟨1, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_200_72) (branchNode_ok (R := 0x10000000000010403) (B := 0x100010001090a000100010e021200) (R1 := 0x20000000000010000000000010403) (B1 := 0x300010001090a000100010e021200) ⟨7, by decide⟩ ⟨1, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_200_73) (leafNode_ok raw_200_74))) (leafNode_ok raw_200_75)))))) (branchNode_ok (R := 0x10000000000010001) (B := 0x10001000109080001000102000600) (R1 := 0x30000000000010001) (B1 := 0x100010001090a0001000102000600) ⟨4, by decide⟩ ⟨1, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_200_76) (branchNode_ok (R := 0x10000000000010001) (B := 0x100010001090a0001000102000600) (R1 := 0x10000000001010001) (B1 := 0x100010001090a0001000103000600) ⟨1, by decide⟩ ⟨8, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x10000000001010001) (B := 0x100010001090a0001000102000600) (R1 := 0x20000000000010000000001010001) (B1 := 0x300010001090a0001000102000600) ⟨7, by decide⟩ ⟨1, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_200_77) (branchNode_ok (R := 0x10000000001010001) (B := 0x300010001090a0001000102000600) (R1 := 0x50000000001010001) (B1 := 0x300010001090e0001000102000600) ⟨4, by decide⟩ ⟨2, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_200_78) (branchNode_ok (R := 0x10000000001010001) (B := 0x300010001090e0001000102000600) (R1 := 0x10000000001018001) (B1 := 0x300010001090e0001000102008600) ⟨0, by decide⟩ ⟨15, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_200_79) (leafNode_ok raw_200_80)))) (branchNode_ok (R := 0x10000000000010001) (B := 0x100010001090a0001000103000600) (R1 := 0x10000000000050001) (B1 := 0x100010001090a0001000103040600) ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x10000000000050001) (B := 0x100010001090a0001000103000600) (R1 := 0x10000000000050005) (B1 := 0x100010001090a0001000103000604) ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_200_81) (branchNode_ok (R := 0x10000000000050001) (B := 0x100010001090a0001000103000604) (R1 := 0x10000000000050003) (B1 := 0x100010001090a0001000103000606) ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_200_82) (leafNode_ok raw_200_83))) (branchNode_ok (R := 0x10000000000010001) (B := 0x100010001090a0001000103040600) (R1 := 0x10000000000010801) (B1 := 0x100010001090a0001000103040e00) ⟨0, by decide⟩ ⟨11, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_200_84) (branchNode_ok (R := 0x10000000000010001) (B := 0x100010001090a0001000103040e00) (R1 := 0x50000000000010001) (B1 := 0x100010001090e0001000103040e00) ⟨4, by decide⟩ ⟨2, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_200_85) (branchNode_ok (R := 0x10000000000010001) (B := 0x100010001090e0001000103040e00) (R1 := 0x10000000004010001) (B1 := 0x100010001090e0001000107040e00) ⟨1, by decide⟩ ⟨10, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x10000000004010001) (B := 0x100010001090e0001000103040e00) (R1 := 0x10000000014010001) (B1 := 0x100010001090e0001000113040e00) ⟨1, by decide⟩ ⟨12, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_200_86) (branchNode_ok (R := 0x10000000004010001) (B := 0x100010001090e0001000113040e00) (R1 := 0x10000000004010003) (B1 := 0x100010001090e0001000113040e02) ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_200_87) (leafNode_ok raw_200_88))) (branchNode_ok (R := 0x10000000000010001) (B := 0x100010001090e0001000107040e00) (R1 := 0x10000000000010003) (B1 := 0x100010001090e0001000107040e02) ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_200_89) (leafNode_ok raw_200_90))))))))))))))

private def V1_208 : Nat := 0x111150001051703171777000001570137177f001f177f077f3f7f
private def VJ_208 : Nat := 0x111150001051703171777000001570137177f001f177f077f3f7f
private def IR_208 : Nat := 0x1000000010001
private def IB_208 : Nat := 0x10001000100010000000100000000
private theorem meta_208 : checkColMeta 208 V1_208 VJ_208 IR_208 IB_208 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_208_0 : (checkPacked V1_208 VJ_208 8 128 255 255 254 0x1000001010101 0x10001000100010000000100000000 (.mk 0 0 [0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_208_1 : (checkPacked V1_208 VJ_208 8 128 255 255 254 0x1000008010101 0x10001000100010000000101000000 (.mk 0 0 [0x2800350025750080006872005222000000000024007300530062003522237205, 0x532300430062240026007b2a00])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_208_2 : (checkPacked V1_208 VJ_208 8 128 255 255 254 0x241000040010101 0x10001000100010000000109000000 (.mk 0 0 [0x450072320022004200444800576700000062005200422247007d7a0000422d2c, 0x2270007f000000001500051300720003790017006400000000001362005200, 0x2200231300037200620042000800350032540004005200])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_208_3 : (checkPacked V1_208 VJ_208 8 128 255 255 254 0x241000000810101 0x10001000100010000000149000000 (.mk 0 0 [0x5322137200732400040042002600434500270000226700491000792900302b33, 0x5400530047000717007400000053006222004300520042000000000000004400, 0x13320022005400524d0068002e3d002d00272a0e000000000032520043004200, 0x4303006300720062005200420000000000000053002300422500630045, 0x530013432246002500032300287800087200740042006824000400520616, 0x5279000000000062005222000400730042004300236313477a00000000000000, 0x6600641700000000000000046332002200431300427200030073230024006200, 0x44534300627224004200041300230300632b0038000800520057000700, 0x40005006400620042000000030062004254000460002f727f00000000000000, 0x22240004004200434500252b00270000000000005463230003220032, 0x4700280025001777006700000022004200430025007424000403000022277500, 0x3000790074000022706f2b000000000032002200531500520042000500740062, 0x52004222000000000000001332002272006203004200660063005700525f8000, 0x54005200682400040000006300227200730043231300302b002d2c00000000, 0x6200520042000000000000000000445300436372006200035600420074320022, 0x5300034300])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_208_4 : (checkPacked V1_208 VJ_208 8 128 255 255 254 0x241000000010101 0x10001000100010000000149800000 (.mk 0 0 [0x137200320022007300520042620063004347002d2b006800272a002833, 0x2a0028400000000000000300442c000c0027001707002d320022260400000000, 0x44005343002200000000000000440073532300520022420043470074240026, 0x2b002529000032000000320023002200482b0025290028381605000000005242, 0x645462005200740072320044432403004200450073260079, 0x230062320022004838003500282c7b00252b000000004300520042, 0x432300720022004562006313560000000000004322230013457266150c160000, 0x436200420063220025732300000000000000442473005332004200, 0x42007422242300262a00000000006200523200220063004300135323007200, 0x3d001d004a4d0000322e002d2c00270000000000000000530013437200620052, 0x54004403720063005200534300623200231500420038130048240022004f007d, 0x440053726300220043230062005200420000000000000000000064, 0x4400622300520300133800732a00270000130c0080002e002d7b2c00000022, 0x2243])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_208_5 : (checkPacked V1_208 VJ_208 8 128 255 255 254 0x201000000012101 0x10001000100010040000109000000 (.mk 0 0 [0x420053007213006232002300224e004a4d80007f007900747b2a002e2c03, 0x430072000000005300620052002200000042002400636500450000224f0000, 0x4f004a002200484d001d26002e2a000000000064000442005200540063440073, 0x520064005416006300534900000033006300620052000800760074002300, 0x44006300534600640054002400000000220016060074244700005248004a4c00, 0x1665552533002352004373004232002200450035, 0x40053002342006300430072006200522600464f002e7a22])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_208_6 : (checkPacked V1_208 VJ_208 8 128 255 255 254 0x201000000810101 0x10001000100010040000109002000 (.mk 0 0 [0x424000475000000000240004006362005200530042320043262900307b2b1303, 0x470000000000000000522244000400430055006300070064005415004e4c00, 0x73232b16000000000000326200050054530022005200680008005700640063, 0x4424000400536200725500757600060063005232002200570042006600640047, 0x44730063005300437a2a23000000005243230042000000000000000000544300, 0x62000800060035007400222a16257b2b130000000000000000520022420032, 0x53004333006200520042000000000000523200423300630043720065004555, 0x150000000000002262006b005b2d16002a002815300000000000440024000472, 0x3300237200623200224800000000233200220052004262006400540063005343, 0x230000004200320022720075650068000500635800000000006352005300, 0x224d0079007400060000000000422200320044330023002700660005040053, 0x723200225200620042540000226400000000420004330043004500440023, 0x5300236232002200520042000000005200650042330043630023006257160000, 0x681e7a002e007d73233b00000000004300625200422200230000000000433300, 0x460076002645232936002f00252b000000000000006200220052004243004400, 0x54767a0000000062007300535200440042220000000000522200320044004200, 0x6345005567005a56000000000032230052002272006204004200660026006400, 0x7300533300540042000000002242006300433300620000000062320022004200, 0x63006200427235002433000000000000002252004304002305001500750074, 0x5400625200442300420000000000000043220005006404])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_208_7 : (checkPacked V1_208 VJ_208 8 128 255 255 254 0x201000000010101 0x10001000100010040000109802000 (.mk 0 0 [0x53004323000300625216006400422246003300322900262a1304, 0x545200420053222300727800440058007900757b2c0028000000, 0x534232004315052e7b000000540073006352004300422d2c030000, 0x72000000002300135300424600520000007200620052007400730042231f2200, 0x807b00302b130000005200224200430000230000000064006300441300620023, 0x3500530500000000000024736200630053003352004222002343150000222500, 0x2372005200620056160042007300485000692900262200000042220023004500, 0x2300437200620042007300522200000063005300627200000000000000533300, 0x7300526200630072005333004300422f0025000000000000442400533300, 0x2b33000000000000000024005333002300437200620052004222002e29160000, 0x2300165800004248000022300000000044002400236322770046367a00003225, 0x7262006400520054242300222800430046450000322f003000000000730053, 0x6400530043720062005200420024152200000000000000000073634200320053, 0x2c00282300000000000044730053006200520042160600052300000000000044, 0x54004452436200420063730016220050])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_208_8 : (checkPacked V1_208 VJ_208 8 128 255 255 254 0x5000000090101 0x10001000100010200000109000000 (.mk 0 0 [0x730052342200240044000478005800792b004900420025460030002629002820, 0x7200530043000400620052004218002700242e2c000000000022000000006300, 0x1362180072004200070006153f006b2200503000434f00290f2d0000000044, 0x4400737200635200530062004232000000530072130062005200000000, 0x6300530062004400437200044d002700740022003437180e0000000000, 0x6332002242005200680053002700160035364700440043004c0c7a2a00, 0x227200000000007332530022006300430062720052005e005400002268000000, 0x4300720062005200420000000000004404005342003273006300430062005200, 0x44340024627300430072004222460026001606000400005300, 0x3d000013423800041f00004229000000530072006200430052130004504e2200, 0x52480046490068007500433500050045000000006200524400534500740043, 0x7400340000420000004400520400240025001500420013000000000000720062, 0x4430053006232005237004f004a00061600444d17132a0000323018000032, 0x273600474e7b002600000000000000005443005242046a006200003208000000, 0x3204005300474e006c004b004900087a00484500000000000000630053420043, 0x640053004300236372006200423200000000000000004200630062, 0x23004500680000005222040000006300532242000710004950007918002616, 0x62006322004300550004005200420000000000436200530044006313005222, 0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_208_9 : (checkPacked V1_208 VJ_208 8 128 255 255 254 0x45000000010101 0x10001000100010200000109080000 (.mk 0 0 [0x42126667000012000000000022121500170036162c0026000022760067002777, 0x5600000000000000053224730043720052004222000000230022004473005200, 0x3224230013005200420022361200000012001700786800260000127000002276, 0x43120072004262005848006300757b00172c2213000000000000000025537200, 0x6500000000005300430052004272007345240000000000000074004400537300, 0x68230026721f0000000000000053120032620052006372000500430074680008, 0x7332004262006300532629000000000000520042003224005300220018, 0x2e180000000000000000447372520053004565005464004200630024233000, 0x5800000000000000000564720042320022630053006223002d00380055740015, 0x4222000500530064004345002500666d460000006200520042222e7300, 0x150005320000007200526200420032002200003200220000])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_208_10 : (checkPacked V1_208 VJ_208 8 128 255 255 254 0x5000020030101 0x10001000100010240000109080000 (.mk 0 0 [0x7362006300720053004200294b00070047004d4f2c220000222e002f23, 0x546300625200722473004200000000736252004200630072005300, 0x2200530052004300620042050015721d007a2c73000000006300627273005300, 0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_208_11 : (checkPacked V1_208 VJ_208 8 128 255 255 254 0x5000000030101 0x10001000100010240000129080000 (.mk 0 0 [0x5200422400430062135707000063005600670062004600351500000013224405, 0x2574640054522473630053230062004200000000002263, 0x2200320023720000000000420053007223001322246466000000233200220013, 0x2300130022730063622b0027675c0070006a645600000000002413, 0x2e231f00000000000000230013523200222500456400542400002200000022, 0x542c00004230004a4e000000000000746400546300625273002600422d24002f, 0x4574251573005300000000000000006342220053000042450078004f4d7400, 0x26061d1500000000006343006200420022002636002b18002800000000000036, 0x430000000000005227000735002300422200450049290025240030003d2b00, 0x63130023004f0049002622002a2e0610000000000073005300526200420063, 0x6552005545440024005300350025005474730043620042, 0x24730053230013320022620063656456006600000074007200547300, 0x1300000000000000000000257473630053522300133200226400542400000000, 0x63007200320053004362006400080006260046000042302c4d24002e0d002d2a, 0x2e23200000000053004300620052004200000000006352005300720062000000, 0x2a280035004f004a00494e4d00000063006252005300422d00004230002f2400, 0x600262900270000000000005300000000000064420054736300620053320022, 0x625200428074005424000000000000000000005300435232002272740054732a, 0x2500726463006232002223002d2c0027003500000000630053, 0x53004300620052160026061322440000000063006200421657005f004f070000, 0x42000062005200422b1074005424000e0030221300000000000000634200, 0x62005200422d000000006322002300620600528000307400542400000000, 0x55004345250035007363002372006200520042000000436300237d2922, 0x63002372006200520073350042000000])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_208_12 : (checkPacked V1_208 VJ_208 8 128 255 255 254 0x5000000010101 0x100010001000102400001090a0000 (.mk 0 0 [0x420032005422290067060043722400262a])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_208_13 : (checkPacked V1_208 VJ_208 8 128 255 255 254 0x1000004010101 0x10001000100010204000109000000 (.mk 0 0 [0x26290000000000007200620052003248002700420026732900282316000d0c38, 0x32006662006400474e2473200078230000733000490000005200534300422e00, 0x2300003200000000000043005222003262006373000000000000520042005300, 0x421200630053004303006266007674005400757900480078001824, 0x35234200437300630032006222002575580055006874005424722000000000, 0x62006373240025000600520042006623004d160c1d00000000000000000000, 0x78230028586200520000225d0068000000005300436323006200524d00000000, 0x321200560027002600257600662423004d000000000000002500642400227400, 0x2f00490026002e2300302910730c000000000000000053000343006200522200, 0x36240000000043720062005200420000000000620052004222434e002d2400, 0x6600452416002e001e00052300000000000000434500427200220d000800492b, 0x4300520042620022006424742c0000000000720032002262540052004200, 0x240053320043004223002272006200527d120500006200520000000000, 0x1503005200636b00690067000800686e0000620052004264007f008074730000, 0x4e006a005e007f721a0000000000000000002400433200226200420053004500, 0x5300620052007800630045580000000000006342003200542423005222, 0x32002325030022727d00000000000000247300636200530043237200522200, 0x6620063005343000062002248005c002865007b005458006812747300000000, 0x62003252005600545a0064000032002200000000000000420032002224230003, 0x72006200520042321200230022290000000022002300640077247200000000, 0x300526200000000])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_208_14 : (checkPacked V1_208 VJ_208 8 128 255 255 254 0x80009000002010101 0x1000100010001020400010d000000 (.mk 0 0 [0x430042120072003222030e0000004300524200322f00000003222e2c, 0x421f120000000000007463005362006400732300250043720052320000124d22, 0x25157473006300526200640053001343230000522a004700, 0x4a00080026004737001700490000000000004300526200420064001373230072, 0x52320012130042264f004c0c004737000300000000720074007c006c004c0c00, 0x450005004322352300000072006200004200000000000000532300627200, 0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_208_15 : (checkPacked V1_208 VJ_208 8 128 255 255 254 0x9000002010101 0x1000100010009020400010d000000 (.mk 0 0 [0x42120072001523000313004322452b24002e0025290027071637001705, 0x62740000000000005342003200240052004323000372220012000000000000, 0x23320013002263005372006200520046003515007573000000230052002272, 0x43002300421222002e003d00287c2c007700470067000000000000, 0x6b0015006200460055005400000000004313220023000372005200426d007d00, 0x6300627274005413122f004c002e002d2c0e170c000000002300222c, 0x4200320022624300547300532300132a0030004b003f00464d0027240000, 0x470042220f507e004900252b24002600000012002272007400000000000000, 0x1200000000000000227400540042000000000000004313720062005200732945, 0x42007a2900262a00083256006616000000001300060035360026152f002e2c, 0x5472006263241322004300424a00474f004600000000000000542463720062, 0x1372002277000000000062001300520053327300222300720000000000000000, 0x531323003200227d7b0000006200520042224700000000000025001500432423, 0x32002272060000620022260000226400001366000000006200520042006300, 0x5200420022620032000000000000000000155463004313240073620052004223, 0x2623000000000000005342005424630043230062005272003200220000007200, 0x245423002616004300252b002822002772000000007200620052007400422200, 0x22720075127400550045006d3c004873007800321e00000000000000004500, 0x252b002737002e7c2c0010000316000000000000000000534200430003230062, 0x4200432313006200527200730022000000000000237200420022122400, 0x22004600354500272c00490000004200122225507c24002d2b00263600000000, 0x224800002259005c58006812002e002d2c0e7c000000000000220000005200, 0x3006200520000000003230000000000000023620003007242137400224300, 0x32200122600002400])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_208_16 : (checkPacked V1_208 VJ_208 8 128 255 255 254 0x1000002010101 0x1000100010001020c00010d000000 (.mk 0 0 [0x4600565700000000000053230003007200521200220026667400760046473e17, 0x342005200226800805d62007d7b00000000002300037200620042220012, 0x2272000000000000006574006466004653005400730000005300434255005c00, 0x52430023004200450049290018150025222b002624000000005200421200, 0x534200430300722200253600737c2b241006000000000000, 0x22002a0056004500262438000000007200620022420043530003005216121500, 0x234200440022260400742b0027243700000000000000430300234225, 0x7222000000000000004300422300627200030052004624007300227c2c000000, 0x422b250000127d7c0000122e0000422f2c00000000004300534200450026, 0x7f002e2900273f000042000012000000000024534200436200000003001222, 0x22120046007300154500000000430072006200520042221225002f2300030030, 0x1e00302200000000007200620052000400124200434700572300030000000000, 0x53420043237200000000004300420025294800280026002737])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_208_17 : (checkPacked V1_208 VJ_208 8 128 255 255 254 0x1000080010101 0x1000100010001020400010f000000 (.mk 0 0 [0x4500000022004d0049002d0042293d4600000023000313003226002e2a002838, 0x500000000000014532200040024430072006200520023134200003200220042, 0x320022131572007565000327001700244a000000000000231300030062520422, 0x5300432313000300722500042c000c00792932000000000000005200, 0x30004007313002300625200253600244e0079006900592922000000, 0x4700262974007f17000042000022000000000053007200231300030062005200, 0x5322002300620052000000000000220023007242006653005267006800, 0x2700000000000000432200287800680052004216230026290c00006200527f, 0x6300430005720074004200732300033200222c2a])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_208_18 : (checkPacked V1_208 VJ_208 8 128 255 255 254 0x1000000012101 0x1000100010001020400018f000000 (.mk 0 0 [0x5342002444004322002500727600660073001606232c00281e, 0x400447718140073004300722d0000520043007200422e2c03000043004200, 0x62725300430052005500540068180063132a14807b00000000000000421334, 0x32007500000000005332002275004200346200000000240032002200440004, 0x1300622200000000000000004323007222004204005200681800370024, 0x2c007e1d7a000000432200422e2a000000430042220013000000620052004222, 0x2242004323000000000023720062005200320022250073430034004500440027, 0x62006300530045003614000400006200630043005500523f2c26000000004400, 0x62006300660077005300000023006232002256003616490000000000420032, 0x2500241400160066000000520042220027006600646757760000000004320022, 0x7200520022420032001444005500430066006400000062004200220052004300, 0x2243004a002700246a0063005300002245187e000000000000040073536200, 0x43002362004200453200227316006359000000000000005200423223, 0x432002262005200425300002263000000320400230042002247430000, 0x42006656006865000022000000000073002362000400250024140016656a00, 0x7400241400160073000000000000000044341400247300522200236200040072, 0x636f5f0f6a000000340043236200004300325218720000000000004222230400, 0x53003200002200000043230022000000000000444300220023004214730400, 0x4c4f7a2318002522000000040063002200530062005200320000000400630022, 0x620000000052430042006b000714000042004300523d3f002e00, 0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_208_19 : (checkPacked V1_208 VJ_208 8 128 255 255 254 0x3000000010101 0x1000100010001020400018f002000 (.mk 0 0 [0x5372006200521500434413000300422d0048180025040000432e2c2b, 0x43005223006200034400420054271300470026500079290000, 0x537200620052004500740025130042350044000052681418004c404d00000042, 0x4200740000000000000052130300420045002526004600434700000000000063, 0x25006418151600060000630043237b0000000015005200050300630023434400, 0x1600005200000000006400731400236372006200000000000003620052004300, 0x24140004005200530062430000000000237200620052041400452a0042500079, 0x44])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_208_20 : (checkPacked V1_208 VJ_208 8 128 255 255 254 0x9000000010101 0x1000100010001020600018f002000 (.mk 0 0 [0x534200434723000324002f220000000063006252004300422300032e2a002838, 0x23720062005200741400034300424800004300720042001426000d0000000000, 0x34200527b0072004b000700464f14150f0025220000420000000000005300, 0x224300480044257b2b1317400000000043007200620052004200000000000023, 0x4373001d00000000006200430052004222037c007a00780007007324000000, 0x4e220044004250150000000043720062005200422230000000530062520042, 0x14001d220000432400250000420000000000437200030062005200450023004f, 0x4d7a00444b0045430048002e002d2a1d00000000004200530043007200540044, 0x50074002425002f230000002200000000000023000300627200740052005d, 0x44720073005343006200465a00522b4a00423f00000063000372006200520042, 0x432200424f000000004303006300622200422e2a0000000000000063005400, 0x300620052004222000042000000000000000300740054005262006324002653, 0x13235200540072006200422200251d000042302b0000000000004473436300, 0x64137b002d0000000043007200620052220042230f0000227d000000000043, 0x2e2a000000220000000000006200030052220042004345002700250073770067, 0x540073150000427400304d2400000000530062520042230003004300250044, 0x42004323002200542b72000300000000430062002242005203006400230045, 0x44730023005262006353004200430600031e002f000d0f000000000000005352, 0x620052004200550045141522000000420000000000000074006400145400, 0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_208_21 : (checkPacked V1_208 VJ_208 8 128 255 255 254 0x1000000090101 0x1000100010001020e00018f002000 (.mk 0 0 [0x5300132300032268000000520025007300630003234e00580038002800084818, 0x5800000000000000005500453500250005046222006453001300032300000000, 0x372684300380000004300000000450073001500050063720074657b00252b5e, 0x2400040362004222370070004c00000000136200220003424700000000132200, 0x63720022230003004413006242000000006200422203006a00000000000005, 0x3220000001300030022004453005272002e2a656b0400000000000004, 0x72005200224200430005007300035328000000420005750035007325002f2300, 0x44531300037200520022006342470000034c0000220000000063, 0x5200154443004246002513000000000063001300034352004222, 0x800590073130030002d2b001500000000000053720022420043230017000355, 0x5645300540044007243030413000000000000422200430052030023002800, 0x452200154e003d007c00797a0026002e2a163f0500004225002f2300000000, 0x640063004222002d2a00797b2b00004300420022000000000000000052430042, 0x224d24002e002d2a00307b2b0300000000005200430042220000000062005200, 0x262a002838160500000000004200000042000000000005625200440045430042, 0x42007424002600152322002d00272a0025000000000000005244430042222400, 0x6300235342004300522400262a00252b0000000000000043720062005200, 0x3d2a0000000000000043720062005200420073752422002325401e0000000000, 0x532242004323240000000000005243230042002400454600280026220c002e00, 0x484d00000023722e00000000534322257b002d2a000042302b00000000000000, 0x2243004426450027000022460000224b0000238000002278000052, 0x2200000023620042006300000000000052005362006315440023004243, 0x237300637b2c0048000000005300432342780028])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_208_22 : (checkPacked V1_208 VJ_208 8 128 255 255 254 0x1000000010101 0x1000100010001020e00018f082000 (.mk 0 0 [0x43030072004222460026760066007324002e2c0030007d002d7b2b151f, 0x24002322405d4d00002207100080007d7b0030002d00252b0000000000000000, 0x437200520042002262000400630000000000530003424300, 0x53420043230003])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_208_23 : (checkPacked V1_208 VJ_208 8 128 255 255 254 0x201000002010001 0x10001000100010000000100000100 (.mk 0 0 [0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_208_24 : (checkPacked V1_208 VJ_208 8 128 255 255 254 0x201000004010001 0x10001000100010000000102000100 (.mk 0 0 [0x440024220023005200426e720062007e000000005200420073005323221d0037, 0x2523520042002200630005670007006468005800002280005a0053000000, 0x23520022000000])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_208_25 : (checkPacked V1_208 VJ_208 8 128 255 255 254 0x641000000030001 0x10001000100010000000106000100 (.mk 0 0 [0x620052000000006362005200530003320022004300022d0042002f00282c3f18, 0x4208007d3d00580064006200480035002d00272402000000530043007200, 0x46004800454d005a00422a2916000000000000001300035343005200464d0030, 0x230003004313004222005500620052004800000000006232002200520054, 0x2c00000000000000055300520054433200420044030063004700640007170000, 0x5343031300232500640054002217000f0d007d00477a0000422d, 0x432332002200440004130072005200426200035600636500750035, 0x53320023006200520003002272750073000800570035130000227000000000, 0x38007d3d002d0027240200000000324500352400040003000000000000006343, 0x2604000000420000000042530023006243005200460000000044420043470028, 0x7d00477a1f000000000000000042030035152900480017002505002a320022, 0x630053007515000032000000000372003200222a000032100000422d2c007e, 0x42004323007232002200520053137e00477a3f000000005200420032002262, 0x743200220044004262006355000548005700276700000000000073006362, 0x2600252900281500000000000052004200226200325665005378001700000000, 0x2a00302900280000000000000000004332004424007300427223000300221300, 0x32002600000000000000524400324200220043070503000000450074002546, 0x15000500425244004543])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_208_26 : (checkPacked V1_208 VJ_208 8 128 255 255 254 0x241000000030001 0x10001000100010400000106000100 (.mk 0 0 [0x53130003420052230000421d00005248004f004a4d0000232d00302b002702, 0x53004333420062000300520054240004006300470007173d000000, 0x2d2c000000423300620052000000420000000000003313000342005245240004, 0x26220000000000004323130003440024003300620052004600070025150042, 0x42320043470027132e000000000045001500740052244600252900040042, 0x3300130042230003007200326200004252004a004800434e0076004626000000, 0x330003002900270023000000000000000372004254002400735323323f000000, 0x5200454600423d001d440d00204e004b00480047500000000000420063320074, 0x5435303006225005244130000003200000000000000620003322500231300, 0x3f004b0049004750002d00000000006244001500053200525500000000000000, 0x620022420052005400322400040003000000522220007040004800, 0x32])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_208_27 : (checkPacked V1_208 VJ_208 8 128 255 255 254 0x201000000030003 0x10001000100010040000106000100 (.mk 0 0 [0x6700000042000000002300130052426300620047003600732a80002e037c2c0f, 0x74330023006200000000000063004300524244004633002366006257000042, 0x54005300670000000000000025001505005404002400630053005242007626, 0x52422b006233002e002d2c040000000000004300420044243300236600560062, 0x262a006200000000006313520047006400430046420000004400630053004300, 0x1300000013330003440007620000420000000000520013630046420073007a00, 0x7a005a2a2400000043422e007d3d002d2c030000006400730053030035003300, 0x73520063005300430000000000425300540044431300000000135242007300, 0x2300422e00004226291300000000430013004252005400480036006424000000, 0x73000000000023420052006400244b0077006327000700477d7f000000433300, 0x53004333002300526a6d000000000033004252005416002324002500640063, 0x2a007e7a000000000000532300425200547400434500156b0000000044240042, 0x5400430000004252005300000000004200637433005400530047160023000042, 0x3300540053004700071600230000000000740064004424330023520053006500, 0x3300544200520046000616004400454d001d0038283d79003600000000420056, 0x5000000422500057a00003300422e79290000000000000000006300530043, 0x52004200004200230026000500000000000042003335005300441523240025, 0x5343])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_208_28 : (checkPacked V1_208 VJ_208 8 128 255 255 254 0x201000000030005 0x10001000100010040000106000102 (.mk 0 0 [0x241600260022737c000000000000004213274400430f000700791500732d7b2c, 0x13550042720022006400530f0062180007157d00000000001500620042720074, 0x400640063006c0075004f0030100f0007132e00000000000000000043005232, 0x2300135250004a4e220000000000000000000552320042005300627200222400, 0x536200420064040075007400130000522949350000524c000052450000000053, 0x4300640007005300450074130500004300130052004200000000000000435200, 0x6200525300541600644400630042270007132a00000000007252006200423200, 0x44430042005300620000320000005300430052320042000000000000000443, 0x43130023220000320000002300134300520046006400573d16000000003254, 0x4200230062005216060076000700555e72007300000000240004006300420053, 0x1d001e7c00000000002300134200250044221500270000000000000043133200, 0x472700000000000000533200226224000400437b167f00004279001f000042, 0x230013320042002262007200525300541800660063670064, 0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_208_29 : (checkPacked V1_208 VJ_208 8 128 255 255 254 0x201000000070001 0x10001000100010040000106000106 (.mk 0 0 [0x5200543200220053440042460043232b007929002e00262a0804, 0x6200520042220055004300640054180025150000320000005300430052320042, 0x5629002e2a570054070000000022520042007700275700230053640000000000, 0x4352006232004200230022000000002233004300236300620042004700, 0x7e006e3e2c002e2a330000000000530043233262002200520000004300622200, 0x634200320022004368005a005800530000006342002200530052003200430062, 0x62004200000000635200530043006200422200004300620042000022000000, 0x4600061600000062005200423200220054005379362a29000000630043520072, 0x4600000000620063150005060000007200230042320063004500620052002200, 0x422245006300432300000000000063620052320053002200431600450042, 0x4200320022727300630053004727004315002500000043720062005200420000, 0xe000d730053007200470007002f002e23000000432300522267000000000000, 0x447300430072005200000000000000001500353244002400525400756a, 0x422c4c0030223300000000000000004222060055452a00260025292400164757, 0x6472004263004300620044320000620000006300430062520042000072005200, 0x6600420056493e002f002e23360000004323006222003d000000000000057400, 0x72002343006200420000001500054300000000000000050052723200620043, 0x7252320022004200740053005600754600002300002300520b006200227e0000, 0x5200423000000000634200532300620052252936000000000000640023630033, 0x2c240000000000000063005362005200423200220033005b2b002a1500006200, 0x740064720032634200530062005200220048002d])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_208_30 : (checkPacked V1_208 VJ_208 8 128 255 255 254 0x201000000030001 0x10001000100010040000106040106 (.mk 0 0 [0x246333004362005200420032002274237200757300670f0d08, 0x42250045230030004f004a4600480000620053005200422d24002e0026290000, 0x3300000000730063362500000000000000003362005232002200440063005300, 0x6400446342005245002500720054730053001623005022002e00282c, 0x43005200424f003d007c006c59005c222c0028230000002473005300000000, 0x5200422f00002207002e0064007d005b005a00585d006d233b000000000000, 0x2936000000000000000043007252006200533200220044004278007f73000062, 0x5300720062005200422200322d2c0000222e0000006300325200530062004226, 0x43006255004500003247007e7300640054002b0050004a002200484e000000, 0x24000400322373004200000032000000000000000542242300043200520053, 0x53337200630062260000222e29000000006352005300720062004222000000, 0x4333460006730062570000000063005323007233006200524200470000000073, 0x2200000000000000000000250524000400152368000700356300640058005300, 0x320022520053006200420000000000002372006227000b000700067300523200, 0x73720063])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_208_31 : (checkPacked V1_208 VJ_208 8 128 255 255 254 0x241000000010403 0x10001000100010000000106020100 (.mk 0 0 [0x250042002838690000426b00002277000063004300420022600050002f231c, 0x53720052004222000000000000000073330053004363522224000544, 0x2400262200273315000000007333007200620052004222000043003300520042, 0x33005242450057000600661900380077004700071700000000000025230045, 0x7200620075490519000000000000420044482400260028752200270d00000000, 0x4546002800062259000000000000000000241443330023135200420022550077, 0x2300540014007200620052440042240026352200252b100000000052004200, 0x730063004333002374007f7c007980002f00282c000000000000000063001343, 0x67240026005575220027000000000000620052002233004300420000000053, 0x4400470076741300737500722c00282200270000000000620044005200420045, 0x4200])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_208_32 : (checkPacked V1_208 VJ_208 8 128 255 255 254 0x201000000010403 0x10001000100010040000106020100 (.mk 0 0 [0x2622000000000000220052424500253500550048005700007200626e19051e, 0x437200620042230052227e001d1f00000000000063520044004206007623, 0x2200000000000000002322334700270042767374007c00670060007f72000000, 0x232b0067006a00767a00262a08140d00000000000054730063005333230052, 0x433300231372004200220073755200540077740058004868000000000024, 0x43005242530044352400250033580000226e0054000000000000, 0x630062440073004300720042270030002d062400000000005323220013004252, 0x23220013720062007b004b2b000747000000006400545200, 0x630052005300332300130062290064005800262200275014001d10, 0x736200630053422233007223001300160047007655007579007c7f60, 0x70026002f007a72007b000022760080007c7f006e006b0062000000000000, 0x6515240000000000240042006300431300233300220054005372000000220024, 0x4230002f00252b130000000000000000231345002500270042002622002d0600, 0x14007300722200350048442a00434500532300000043007200622200, 0x2400721400000000520042260065004600060053004300721438002e000000, 0x264474720062005200422473005323220000000000530043420044007323, 0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_208_33 : (checkPacked V1_208 VJ_208 8 128 255 255 254 0x201000000018003 0x10001000100010000000106020500 (.mk 0 0 [0x30042450055047200620074000700737b17003600462a002d002524161d, 0x1720000000002300720052732200000000005300035243007200420000000000, 0x221300720000000000004274240072220025006500530035156000700007, 0x624200520064006300720047350073003300251400242a7b222b002613360000, 0x23004600427a0000422600302200000000000000000000000000440453230003, 0x42000000000000000000150064547363521400530004007424003500250044, 0x520022007400737b00480043004200252c00302b1e3300004200007200620052, 0x1400230053554500527200626e00000053004300720052227e0000000000, 0x43002300137200520042225800000042226000002262005a0053000000, 0x2c230414000000422200000000000000226655007504006300746f7b007c7200, 0x2300720052227d1c000000000000000000225300540047174e3d00262a0037, 0x42720006460065006200355500750574000000522248000000422258730000, 0x80137b007d3d0030002d2b071600000000000000000000002453002322430003, 0x250073006569006268000000000024000343220023004244007358005a5d00, 0x1300000000005372006200424300230003000023000300420000000022001545, 0x76240000430072006200520023004200000000230003005200420022720062, 0x223500645403720062007300525647000000007200620052004222007a005a, 0x4206000000000000050063006200424403005224002322570064000000000000, 0x4323001300247400630062037a006d00000000002300622200130003534300, 0x54004400720022002353130062527b000000000000000053720052002242, 0x32200130053554300624200370063670000226b69006400002257007d170000, 0x1700150000000000001342002200457200625500645400000000000000002300, 0x67400734507000423002800270026242200250500000000230072220013, 0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_208_34 : (checkPacked V1_208 VJ_208 8 128 255 255 254 0x205000000010003 0x10001000100010000000106028500 (.mk 0 0 [0x720062000000230013270028004278006000470077006e006400501420001737, 0x6200524400431400042500450042062400260028220027000000002200130052, 0x18156e000000530043007200520042227e001f001e00350000000000000000, 0x53000000220000000000230013720062005200144700260005004222002757, 0x63000500430072220d2a002d0079007500742c1400000052004222587b13005a, 0x4424720062005200420073004322000000000000000400627300, 0x446343002372040024227a007774])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_208_35 : (checkPacked V1_208 VJ_208 8 128 255 255 254 0x201000000890003 0x10001000100010004000106028500 (.mk 0 0 [0x5400444323000352004249007727000700240028006400720047002636002d2a, 0x22006300620042520053004717040073007900747b2700000000000000, 0x74006424000428002f2200000000004200530072004323001303222e000000, 0x23001303006200520042440043470000000000434200720062005205, 0x300730f4f007d7a002800000000000044240004720062004252430038004800, 0x32200000000005300435200227200621500])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_208_36 : (checkPacked V1_208 VJ_208 8 128 255 255 254 0x20100000009000b 0x10001000100010004000106828500 (.mk 0 0 [0x630053001343005200474f2b002500640042370000222e000000422200442f23, 0x7300030063005300135227002800470045354800000000000044030062007300, 0x22420062000000000000001500050300132262420043445e35580000000000, 0x13000362007200520042156e00004200000000004500256400440073004372, 0x625243001364000000224500250000000000004222035300547a1700000043, 0x722200620042005200537a570073005f005a564f00000000030072, 0x42000000520044004500640042462a431d00004300])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_208_37 : (checkPacked V1_208 VJ_208 8 128 255 255 254 0x201000000090013 0x10001000100010004000106828508 (.mk 0 0 [0x5b550000000063004323720013000300524800000053002313002258003515, 0x2254005300470026000000000000004424005273006342004353230003006256, 0x6203130072005200220000002400422244000000000000247300130003430062, 0x530023001342032443007200442922002d00262a1736000000000043, 0x3130023534372006200520042007500452200250000000000, 0x62005222002526230024304400000000002463007213004323000300527548, 0x6213461600550052005300742423002622002500000000000000431300030072, 0x7200622200420343004400790006007e007480545800000000000000000007, 0x23130000000000000062006400444224132200230003435c00250000000000, 0x2252005444561e002d0006666d000000000000006200640044000342242243, 0x530052620023430022130003007200004300034500000052000000, 0x74806e00000000000000002200231335004200440600550052566400747a62, 0x7300000000000300422200137343005200535f005a5d00000000540053007257, 0x53000000000000005423002400520003004200431663007213007656005500, 0x42002213035200730074006454])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_208_38 : (checkPacked V1_208 VJ_208 8 128 255 255 254 0x201000000090003 0x10001000100010004000106828518 (.mk 0 0 [0x7b0026000000750045350074000000004265005500520076355d006d1c363b20, 0x2838007d3d1c000022000000000000002400730063431300422200231500252b, 0x640050003022000000000000004224002522440043002e004a47002d00272a00, 0x242342225d006d00000000000000000044035343720062005200422600062500, 0x5700484d0030007d002d7b2b00273700000000530003235200000000000044, 0x2a16000000000000000000000000004462534200522413030073002322004347, 0x4200540050004b004a0078005200484d003f0030007d002d00737b2b00000075, 0x13530073007200525000000023000300720052227d7b000000000000006222, 0x6203007300727c007900000000230003720062130042002260000000000322, 0x2b1300000042037e0000000023220013032e007d7a002d2a0000220000000013, 0x76002824230000000000432200425200542336001600000000230003220024, 0x720052227300630053000072005213007e002e00000000005200224200530043, 0x7003600434f007e007d7a0073004200000000000000640042436224002300, 0x72006200522203])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_208_39 : (checkPacked V1_208 VJ_208 8 128 255 255 254 0x201000000010003 0x100010001000100040001060a8500 (.mk 0 0 [0x24001f16000000000000000000530342450055007300747b2c0028162200251e, 0x220045157b00252b0026000000000000000023524300227404720062007e002d, 0x5372006200520443030023004224])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_208_40 : (checkPacked V1_208 VJ_208 8 128 255 255 254 0x201000000010001 0x10001000100010000000106020102 (.mk 0 0 [0x246462006300537200522246004b0047500000222500007200620052302b1537, 0x5424000000230062005222000000000052232200246400620000000000002300, 0x44002800472400260052220007170000000000530043003363620064005200, 0x4b00252b222400267672000000000000000000640054726243005333002325, 0x60052560065007e006c736880000000000000000033006200236374460042, 0x62005200332200236366561d0000000000000000430032003322002362670057, 0x4453232400333214630062220027007377007c000000004300, 0x2325004548004356005b004a4700572c002800272200000054007363000000, 0x26671400000000000000000000000000000054625333320042004400522414, 0x544300440024005323002232004272005274680077004700002276007980, 0x322247000000000000223200527200737c7b5600002276365700000000000000, 0x4372005232003324006222002305634d4c00000000524200, 0x4300620052320042270026002d4c22004700062400000000007200225232, 0x22157400000052004222003246000032002300227e72000022760000000000, 0x2600522200000000002300620052320042002266567900000000005300623223, 0x2300426222000000000000000500640053003300623600230608320042002800, 0x227f000000420032237a723e152400000000000000533200556424006300, 0x44003262005200420005747300670050004320002f0053006522, 0x624500552272002574000000])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_208_41 : (checkPacked V1_208 VJ_208 8 128 255 255 254 0x401000004010001 0x10001000100010200000100000100 (.mk 0 0 [0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_208_42 : (checkPacked V1_208 VJ_208 8 128 255 255 254 0x401000002010001 0x10001000100010200000104000100 (.mk 0 0 [0x35300540023430044220027240072620f000002370064007f00570063004717, 0x22125500357300030500757400000000000000000000003525001500057412, 0x2001225240072032e0000005200124200442f2c000000000000000023000242, 0x4300524202000042004300520057002708006c005c28000f3f7c0000000000, 0x52122300030042002202780800000000000000006400540024631244530072, 0x230044685f005c0057530000004300030052000242540000026c000000000043, 0x200030000000000620042122200230002004400550005007300630000002200, 0x722d000000000000000000000000250500156453520054002463124442004323, 0x4c00454e00000000000053230200032200124200437800000012000242004300, 0x544240053526525570000000000000054006353230003022200152400124700, 0x1242004315000022001200002200120000000000000000230003020022001200, 0x23000300720062120022001800270000000000520002005323220003007200, 0x6243007200520203004222270047007324003600381f004b50067c0000, 0x120000020000000000150074020072007300460036242300030000000000, 0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_208_43 : (checkPacked V1_208 VJ_208 8 128 255 255 254 0x401000000010801 0x10001000100010200000106000100 (.mk 0 0 [0x25291704000000220023430000000000233200226200634358004800381808, 0x7f007e7700004279222a2900000000000000000053420043453523222a0026, 0x230015702000002200000000000000134300442300000043720062005200421f, 0x65450500252423325900500040005e6000000000000043720052004224132200, 0x634200430072222300000000001322002362433f000000000000004215002700, 0x2f00252b171300000074730072000000000013220023003262430000000000, 0x292300262a3f00000000000000000053002342004345222a0075730079002629, 0x440043720062004200742423325f006f1f000000000000430052004222, 0x2a00260025290028000073007200000000006300434200622322002400270000, 0x3700270007471713000000000000000000005323420043007200522400351522, 0x2a00004300622257000000000000006353620042322a002200302b0064005700, 0x52320000000000637200230062002400250015004243003f006700523229002e, 0x4473005300430500253200422300520022626a00660000320000004300, 0x54000444004300264500252300222900270f00000000447200520042000000, 0x2400040700770026230022293f00000000000000000062004232005224001505, 0x2a00262904000000000000000000520053007200623200434500270500250042, 0x72460005060028780076770000000063002343320053006200520042002279, 0x52004200230062220000000000000000000053620052443200220043230042, 0x74726e000000002300220074007372470027007500256f056800000000430072, 0x7300270000224800580000224c0000223e000000000032002200350025450015, 0x2300520042720000000000000000002552445332002223004200247400157200, 0x3200220044720073630064240042002656460052696a00000000432200, 0x2d732a00000000000032004424530043006200520022720073005400000000, 0x52004222040062434500160044007917002700267a23, 0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_208_44 : (checkPacked V1_208 VJ_208 8 128 255 255 254 0x401000008010001 0x10001000100010200000106000900 (.mk 0 0 [0x44222400630072007300280800690068650080002f2300000062005222757b1e, 0x44004323004600260672220027742420003f0000002200000000000064005400, 0x72005e00705f007e005b0057005260007f730080000000000000000000250073, 0x2414005323006222000000000000000000432200230062650300641400360063, 0x54430044])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_208_45 : (checkPacked V1_208 VJ_208 8 128 255 255 254 0x403000000030001 0x1000100010001020000010e000900 (.mk 0 0 [0x525300442463004372000413007300622300422b0025290f0040002720, 0x640054004424000400730072451523003d0030007d00257c2900000000000000, 0x400721f13000000430300422e2c000000000000000000130052004200057400, 0x4717230003002400422d000000000043230003004200442a0077004700272400, 0x423f00004300620052040006737c000000000052004300620400730064006300, 0x42006300440062005200780038180000005300430052720062004230001d0000, 0x42006300527b00000043030023620000421e7d00000000250015000500437200, 0x5343720042006403005200004263004a0e00000054005300457200, 0x4363000300527500650064687972170000000000054300425303006400540052, 0x442400042503060d000000000004534300630300640052000000000004005300, 0x500030064004443520042240004002300625700005247000000000042004300, 0x3525001500054300362400040026766200070300520000000000, 0x43000347005700480030004b004a4d00060d00252b0027000000000024430042, 0x52004207000817000000000000000000520054004463005372006200420004, 0x43620052007200422b000000620004007300420063005200532300033f000062, 0x400421f002f002d0000000000047300620023050063005300030000000300, 0x62005200450064005443004800000000000043450005004403007200732324, 0x62005200461600640007240004004250005b2f001f7c18170000000000230342, 0x620063230003040043130042000000000000000053430063037200, 0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_208_46 : (checkPacked V1_208 VJ_208 8 128 255 255 254 0x403000000010001 0x1000100010001020000010e020900 (.mk 0 0 [0x1700000000000000000044730063620053004323722400260052220027031507, 0x2600282200273d00000000007300630053030042002205002572005500470037, 0x62005230002f00282200252b00000000000052004500232500460044482400, 0x74007600524400620046260000000000005200230300720074002e2c7b000072, 0x2303730022722a19350500252b7c1e00000000000000530043231300720003, 0x730063620053004323720052242200252b031f000000000000000000000014, 0x440053004300227200426400526200730063302b0000000000000000, 0x4300721513147f7b0000000000000062220014034400630053004513722500, 0x52221400231380000000000000000000005400445362005224006303220005, 0x7200522200440063004300531314240315000575000000000000005300430362, 0x3130024220005150000000000622472005222000555650000000000000000, 0x220055450065682905000300270000002300031308000000000000002362, 0x1400000000000000534372005224006200640063004714133f002e7b00000000, 0x2400520043030072006216006315000513])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_208_47 : (checkPacked V1_208 VJ_208 8 128 255 255 254 0x1401000000450001 0x1000100010001020200010e000900 (.mk 0 0 [0x24000400632300030022002654470000005300444200430057006500647d14, 0x258001d005b001600565d000000000022002400046546006700264457000000, 0x464d2b2a002d24000000004300445400534200000052004266000400180000, 0x437200620052000242004500000000005300520074020048])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_208_48 : (checkPacked V1_208 VJ_208 8 128 255 255 254 0x401000000450005 0x1000100010001120200010e000900 (.mk 0 0 [0x43004246000000000000004300520042240004141550004b4d2f402922, 0x530062420043020012000043])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_208_49 : (checkPacked V1_208 VJ_208 8 128 255 255 254 0x401000000450041 0x1000100010001120200010e000904 (.mk 0 0 [0x4302001222004200460026005545002500542300242d59005652570037, 0x2000000000000022258230046006500244200252b0064000a000000000000, 0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_208_50 : (checkPacked V1_208 VJ_208 8 128 255 255 254 0x401000000450001 0x1000100010001120200010e000944 (.mk 0 0 [0x55001564045300520502002700450025002423007200220026471412, 0x24026400720004430042460067002e23000000432300622200265700000000, 0x2200420002520053150075007a00262a002f002e2c0000426e04000000000000, 0x2300005222060000005222000200420000005200422200020000000000002362, 0x20000000005420052005402007300772c0000426600723e002f0e002e, 0x5462000573007200026f0000000053420043230062005280007d74007f000000, 0x2302007265006353005279000d5d005c005b00560000000052004200, 0x47002e2c14383e000000000000242372006200224300420002520053000000, 0x720062005200024200432b0027002624000000000000004300424f0f7b006322, 0x570000000000230072004200150553005200570047002676670f020000000000, 0x2200000000000000147342002200430065002500632300080046002600626652, 0x262a0000004200430052000400732300228040000000000044007300145342, 0x1400045342430072006200520000000000000053002352430042462922002d, 0x2e0e2300000043005200420066007200550063004515000530002f2200000000, 0x5740000000000002400041452430042004546000043007200520042262a1500, 0x2b00252300004300720042000000420000000000444352004200530045006300, 0x5200531404006300470073001600050600464f002e0e15, 0x427200000000000044002443620072004252005300470063232c002f22161500, 0x2205000000000000004323720052004262002400632a00450026224000000000, 0x737b222300296962000000005342004322002363000000000063520053420045, 0x7222000000000000430023720052004222737b00000000000043720052004200, 0x43620052004200552400232572220000000000005342004324, 0x423624202002436002800570026006400630047002e2a002f22, 0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_208_51 : (checkPacked V1_208 VJ_208 8 128 255 255 254 0x401000000050021 0x1000100010001020200010e400900 (.mk 0 0 [0x527b08007f00004300421200000000640044001443007200620042225b7a302b, 0x5b007d25000000004372006200420000004200225200530000002242004300, 0x4202002200000000530052001200040076003626004600160075420045007415, 0x3224200432e2a0000002302000300630072006212004b807b00000000430052, 0x720062420043005200464d006b697d0000430062004273080000000000622300, 0x14000000005200422200430016003515000000000000000000446322145300, 0x200000000020053550062046650000e004b00560073057d000042004300, 0x44302520042005346005800470056001600625500242229730000, 0x4300450063030500420222003f2f000000000053420043006222020e00000000, 0x444420043153d000000000400020043154200000000000000537200620052, 0x122600164442004300272a004600354500000000000000220012020055000545, 0x720062005200422200120205230e0000000243000000000000005300622200, 0x462f7b00000000000000025200530003430046006300550835050000000000, 0x1200220048007700457e570000427f0e004c4e00000015000402007a00200076, 0x6400635200530075550000000000000000530043237200620052000242240073, 0x7200620052120800460000024a000000000000000022001202050400745400, 0x4200432300030062005200120200000000000000000000142300030204440553, 0x44000453])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_208_52 : (checkPacked V1_208 VJ_208 8 128 255 255 254 0x401000000050001 0x1000100010001020200010e400920 (.mk 0 0 [0x43007200421200000000020052005427003700471400252f003f00302203, 0x4300422446002800252900260000000000534200430072002500742b24003515, 0x7200656300646d5d0080007d74007e107c0219000000421200000000000005, 0x430045006400220073230026270500252b7200000000000000004522002505, 0x420043730023250045147a000a00282200270076007477006700000000000042, 0x252b007872000000420027004522002500000000000000000000004424000453, 0x2c04000000000000000000005452004243006200446414007300632300242200, 0x1d007f004c00474e00262a000000220012027d000000220012027e7c002f002e, 0x62220012020000000000434200150523001200000000220023050075005400, 0x2e0000000000024400430025006242122f2c0000000000004352004200530023, 0x27370000024c787c0000000000004300150005023500250027372400720012, 0x20000000000000000230062220012002602007500744442004345002529, 0x127d740800000000000042002200530075000512150035002d080028001d2473, 0x5000000004323006200520042028000000000004323004202002200620052, 0x5200421243004424230026000000000000530023524324000e0d, 0x1d007a00180500000000000000005400444352006200420200632300261224, 0x5b24000000000000000000540042430062004424020073230072120022002737, 0x4202220023005443004400626600730026000e007b006b00])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_208_53 : (checkPacked V1_208 VJ_208 8 128 255 255 254 0x401000000010001 0x1000100010001020200010e040900 (.mk 0 0 [0x4002500050044520053432300722200020024004d0042462a00262900280820, 0x300624300425800000000255300620003230052481800000000000000000000, 0x3002e0026290008006c00070e0070007b000042650000027e7c0000002300, 0x2800683d000022000207030a0080240004002e002d2c00000200000200000004, 0x72000000000000004352005400636402007400730072230062420044002700, 0x7400730022000245242300000000020000000000542352004200534300260044, 0x3572000500])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_208_54 : (checkPacked V1_208 VJ_208 8 128 255 255 254 0x1000001010009 0x10001000100010600000100000100 (.mk 0 0 [0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_208_55 : (checkPacked V1_208 VJ_208 8 128 255 255 254 0x8001000001010201 0x10001000100010600000100000108 (.mk 0 0 [0x45740054532300032200260007477217000600462a002d0025241600801d, 0x7200620052220000000000530043003363720062005200000000000000, 0x4200220064633445002500440572240003006700274700570062005000371720, 0x4300627200522414002c222b00261306000000000000000000000015, 0x504200000042000000000005140024002c732a00760030002622720080000000, 0x5446620000000000000000154300330072002363141300030500252600624c00, 0x6333000300340057005b006a00540000000000050003230013342a0028005700, 0x5300331400344300232400302b130000002414002503000000006400240013, 0x6434630024722b002573000000001500540044005334004300000000720044, 0x6a00686e007f007e7273006300801c0300000000000000001600650035450015, 0x5225170073002d00302b00000000000000441400346700570052005e004e00, 0x580000007200522268731c140000000072005222000072001300000043006272, 0x6b006a000000000000003324002300627200522200156900486300535d004d0b, 0x7e00000000000043006200340063003323220024005274007c720000227b00, 0x432900252300000000000063002322430053003362005272006400080080007f, 0x2e002d2a17160000000000000000000052240072000563330053222a002600, 0x2372005200130043006222004600270026004466000062560054000000232267, 0x5200733300630055720005000000000052330053001323220000000000630033, 0x430033630052240023257413007222002707050000000000226200, 0x62005200135300430033007222002524003423002800274d0d170000000000, 0x332300720062005222000000000023220013630033007265355d0000000000, 0x4300330023132400220026004463006600540072006800000000001343, 0x2535000072006600000000000000235200620024730072222a69005400670000, 0x7200520017003400282300080027002674242200])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_208_56 : (checkPacked V1_208 VJ_208 8 128 255 255 254 0x1000021010201 0x10001000100018600000100000108 (.mk 0 0 [0x43003300230003520072227500550005004424142500454d2a002707002e2c13, 0x431600652a002800577700250000530043007200620052000000000000000000, 0x2262005200420064004474007323722c182a0000000000000000232246002600, 0x6463487200000000005300430023006273720052222e000000000000005300, 0x1d00444d220000630053006200227d0000222d0000627e7a0000000042440022, 0x550076004500000053230062000000000000640054002362006373240000622c, 0x7600740007002600450025000022000000000056167300060075006500530062, 0x6273005372000000000062005222065500])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_208_57 : (checkPacked V1_208 VJ_208 8 128 255 255 254 0x1000001890601 0x10001000100018600000120000108 (.mk 0 0 [0x280044004b00000062005213001500360054004430004a24002f22002d2a0d, 0x462c00280026222a000000000000000072006200521500250013002633004347, 0x62005200642700540024005300470056])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_208_58 : (checkPacked V1_208 VJ_208 8 128 255 255 254 0x1000001090601 0x10001000100018600000120800108 (.mk 0 0 [0x332423001300261674007573720052220000000000242200232b740072153d0d, 0x2313006200006300530043007200624f00482b24420000000000000000004300, 0x4372005222001373236848000000000000000035001573006372640044004300, 0x4d005b3615740044003400000000000000000035240025330044640034005300, 0x53003300634300470017004d5d64006d68000000000000000024132200232b00, 0x2533001323220024003500450054737200740052000000000024220023, 0x62002322001372730052005300780015635d00000000153322001300000000, 0x4d004a00000000000064620063670044500030004b002d2b00785e0000000000, 0x674700000000000000000072440034732300132200246400536333004300524f, 0x67006a0054005200000000000063002252005300623300430013007257003700, 0x520023730072223d000072006200522f00252b1f1d00000000006400636243, 0x43006222130072305d0000720013006200224d00000000440053004300330062, 0x5222000000000000001362007223005222630064340024007535001700000000, 0x13007223003363352200150055450017000000006200522213007230000000, 0x35001500430600260024052a452b0025234200007200620052000000000000, 0x767a00782b000700001300720062262a002f002e2334000000000062000000, 0x3300530062720052000000000000000054003372005200736300622200442c06, 0x223000252b3500000000000025131533000536000072006200000000634300, 0x62220033050048002700761600650015452a00000052001363006200722f00, 0x336200630053737200522200000000000000000024001363004323, 0x72000000000000137200620052222c2a006805006a005d00650064004d1500, 0x2400450043224e2c0007050026002f002e23002d2a0000000000220024557473, 0x76002806000800260025230024222a00000000000000007200620052004400, 0x635200530043007200621527])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_208_59 : (checkPacked V1_208 VJ_208 8 128 255 255 254 0x1000001010601 0x10001000100018600000120080108 (.mk 0 0 [0x6233002373720052007a004929002622002d7424001f16000d, 0x6274720052242250003000252b00260000])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_208_60 : (checkPacked V1_208 VJ_208 8 128 255 255 254 0x1000001010201 0x10001000100018600000120000508 (.mk 0 0 [0x230000000000000024630023007262004400530043005200640075152273061f, 0x62152d4200000000000024005200420063002276003600650035002573005372, 0x4f00000003720062480000720062006300033000000000530063003500137200, 0x237200621324000314000000030072130023490d0000000023720300130062, 0x1303000000330063002300002303007f72006200000000006300530043, 0x245362005200441400720028006600432200252b0063004a2a0026131503, 0x53002344006200347400437200522c00280027222a000000000000, 0x53004372005225360026002875220000000000430054007324720052220000, 0x2272640073006330002d2b000816130000000000000000004424006362, 0x622272005364006323002400737b004a000000000033002300227424722000, 0x2e004a00000053004300627200522f002d00252b0026000052000000000000, 0x62005237002e2a000000000000002300726200520005452200650035004315, 0x2423227200263e004800434e0000007263006200522f004a002d00252b000072, 0x22620052006372000052000000720062002200460026000000000000624500, 0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_208_61 : (checkPacked V1_208 VJ_208 8 128 255 255 254 0x1000001010001 0x10001000100010600000100000308 (.mk 0 0 [0x6222007472007500452500000000006200522255005300423800430065302b15, 0x4424147300520063004300722200006265000f40490000000053004300, 0x5200637300232200240042741d500000220f00267600007200230022000000, 0x80000052757b0000000000001473330052006300530043002322000000000062, 0x2223000000000053003343002372005222006265006b7000004300620052, 0x53630043230022140062000000000000330024720052007363006222, 0x2f00252b0e000817000000000000004424140053630043720062007300522300, 0x53720052224634002600552300241400430042004d4c3f004b00007200620052, 0x630062530043237200520000000014005372230000220000000000000000, 0x8040000000000033002300530062720052004300670046160026002522000000, 0x626616007600260006452b004b002f002d0055002524720052220000221400, 0x635200530043007200622f2200252b0000000000000000000053004323, 0x7b00474500006265000000005300430062005245005500473400083035004b, 0x245300230034646200635600000043230800330078000616007672, 0x44003400731400532300434e1d0057003372005277007c00000000, 0x572277007c0000000000640054003444007362005200420063005372000000, 0x7300536200637444003435001423004300337200524e18, 0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_208_62 : (checkPacked V1_208 VJ_208 8 128 255 255 254 0x1000008010801 0x10001000100010600000101000100 (.mk 0 0 [0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_208_63 : (checkPacked V1_208 VJ_208 8 128 255 255 254 0x1000004010801 0x10001000100010600000109000100 (.mk 0 0 [0x440053730062004200562423004d00000000520042004b002f002d2423081d, 0x4400450030002529120000230062002200527500203500000000000000635233, 0x220524730053237200000000004300633300230072006222004200, 0x500000023420022002458000000000023007265552500050074005448120000, 0x7200225200425d00660000000000000000263300722245004473230016006424, 0x330053004300527300164200440000520042272423002d004d006c0064000000, 0x4d002622002d240080007e720000003342000022000000000000005422002563, 0x63520062004200000000000000444200450062060025000573005323002800, 0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_208_64 : (checkPacked V1_208 VJ_208 8 128 255 255 254 0x1000000090809 0x1000100010001060000010d000100 (.mk 0 0 [0x23720052005500622215002a006400430032002900252b004800380818, 0x6200006200527600000000000042004500153505002523002226071f13000000, 0x5300334300632200327200750025050064006700234000302b00, 0x23004232630043002200000000006300534200430052330023320022, 0x280064170043152330000000430032420022004400650064006200480035252b, 0x5200230072481500000000000000523200220042730047006300770053003700, 0x16556a0000000000006222002353004300420063466a006800055800006200, 0x6300533342002300520022004654000000004232002200450005006c2c, 0x23520042320022573500640054006200480007270026004750000000, 0x5001e00472700073e0e004c4e16000000004400630053420043332600000000, 0x4200000000002262006a005a29000022330000002372006200520042, 0x17731f4e002f237a000000007300530043002363007200620042222d002e2a00, 0x4200000000000000334200320022722700260047006400540062004800430037, 0x23006200000000420032004333006272000000004322003200330062005200, 0x50054520044620042006373220023007206463600262a170028000032002200, 0x5343001500332300422216002f00252b00000000000000000000003500253300, 0x5300134300330072005200420000000000000052620072006300])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_208_65 : (checkPacked V1_208 VJ_208 8 128 255 255 254 0x1000000010809 0x1000100010001060000010d080100 (.mk 0 0 [0x522200440073005300422327004750000042252b002d240000422e2c1235, 0x7270047500000004400720062005200422225000000430052004200000000, 0x220000130062005200220000000000005342005213007222001a004900540048, 0x4300720033002313005242482400264600442c002800270015, 0x6200535213003346161200000000002212002b7b0046007500760017731e0000, 0x7400642400256313556a00000000220024004342130033560000000022002400, 0x2200231300000000000000000000070076002600060500443322004200237200, 0x4333520044004222000022255024002d2b0026060000000000442400730043, 0x6443006200630053130023250074000548000000000000000056004600050074, 0x4c002e002d2c00000023420022002458000000000000000055245222003300, 0x2200000000006300533300234213004400220000000000534200432313002226, 0x4272240026002822002500792b1700160000])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_208_66 : (checkPacked V1_208 VJ_208 8 128 255 255 254 0x10000004d0801 0x1000100010001060000010d000108 (.mk 0 0 [0x127400050065730072000000000000422300221273007268005776002667, 0x42003500260007000634003200221230000000520032002212252b56570000, 0x340024720062004263004323520500320022120029452600000000440043, 0x232b470000003200221200000000320043006200422312002200000000000000, 0x440022720073630062004212252b0000000000000042220032242c00073300, 0x444200227263006200430032121845300000000000330032, 0x126216000500230042220000000000422212004d0049002d462a002627, 0x4c4e290000121d00080000000000000042220032230016360035440024150000, 0x340052324400242300227200620042120015630064180007003300, 0x52165600767e0000000000002342220032127346000000423200003200000000, 0x3212300000000000006300533342320052002212252b00000000001200157400, 0x22004200533315560054180008240023500000000000422215005300, 0x1200080076005315003500000000000000631534002400532332120022000000, 0x5200420022])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_208_67 : (checkPacked V1_208 VJ_208 8 128 255 255 254 0x1000000450801 0x1000100010001060000010d080108 (.mk 0 0 [0x57005300000000002352004222124f000000002362005200320022125f003707, 0x1564233200220044004372004274246300620000002312003200220e006c006b, 0x7500350025004355007600260053726612160000000000000000000000250500, 0x2200230042640054737408006a62675600000000004200320022740064005200, 0x4d0045007a00000022002a0044002600252900000000000000000024530043, 0x43232918720052220000000000000023320022150072050075736200630053, 0x2423120022620052006300537a008074390e000000000000000063620053, 0x66650045550000000000001223000600153400432224002675007f73000000, 0x43230062005212002200000000000000002200126200524269005300671a0059, 0x320022262300464d0030002f002d004c24002e2c000000000000634200, 0x26000000000000003200226223004700262473007a0075004476007b000000, 0x432372006200520075000546005674005434004400422224502900252b, 0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_208_68 : (checkPacked V1_208 VJ_208 8 128 255 255 254 0x4001000000050801 0x1000100010001060000010d400108 (.mk 0 0 [0x2629002800000000000000002400523200720022004212792a23002629180f, 0x120045240042220023250047002800771d0000000000001205002500424623, 0x322300520047004515007500222c007700262a00767912140000000000720052, 0x52006300530043007229004746230026222c00000000000000720062004200, 0x6300537227004800475000003243002f002e2300302400000000000000002473, 0x467400430000000000000042002232005200])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_208_69 : (checkPacked V1_208 VJ_208 8 128 255 255 254 0x5000000050801 0x1000100010001460000010d400108 (.mk 0 0 [0x7300436200633500057400421200140000122a0047004d46292c003022, 0x2900000000000073530052006312001600320043004262006400542700000000, 0x24147362004200630043120072270000127b002d000740000062006300424750, 0x4300726200632700440042000000006300534212007200620052000000000000, 0x64005400341200000062006300430072004212000000000000002414127300, 0x321200747263004300642800304d002e00000000630053004300526200720042, 0x530000000000000014])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_208_70 : (checkPacked V1_208 VJ_208 8 128 255 255 254 0x400001000000050801 0x1000100010001460400010d400108 (.mk 0 0 [0x32500000430052003200226f000000000043220023520042003262760b1267, 0x146372532300620052420032050034004300221600, 0x30004c00764d002d24002e2c0000000000000022001254247253230042324e, 0x53230022000000001200000000006353002372006200520022120029005c2a, 0x54004412140074003473004300062f2c00000012002372002676000000006352, 0x52320042003412002223002a0006260046004300000000000000000064326253, 0x32001200630053006200520045220005350044002600000000000053006200, 0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_208_71 : (checkPacked V1_208 VJ_208 8 128 255 255 254 0x1000000050881 0x1000100010041460400010d400108 (.mk 0 0 [0x8079341a0000000000000023007263620064004400270015675800262a003818, 0x1565007500770027160000000000005400320043246200630053150077127600, 0x2272007400547b006757004600750000000000002300227200620052122500, 0x26240000000000221224280077002716000000000000000053006200432312, 0x2f00252b0080007c4800001268002800000000002800767462000500650046, 0x4216000012000000000000430023003400736372006200520042007522120005, 0x6352005343006222002300])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_208_72 : (checkPacked V1_208 VJ_208 8 128 255 255 254 0x8001000000050801 0x1000100010041460400010d400188 (.mk 0 0 [0x7200620052001200000000720062005224220012002327002d0d003000252b32, 0x6242004323002228004600252b007700272012000000230042004312000000, 0x64200432800770046002500270700302b1400000000000000005372005263, 0x4322002352005357006463006200480000000000005372006200520073230022, 0x4323002d2c742400000000006200425200430053742415000052000000000000, 0x530023720062005273420043457400550025242200000000000000224200, 0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_208_73 : (checkPacked V1_208 VJ_208 8 128 255 255 254 0x1000000050801 0x1000100010041c60400010d400188 (.mk 0 0 [0x342d000000000000147300625200530042004300740044630064282f002e2c32, 0x120005250015494e00000000000000050074002400521272634f004c00430064, 0x530072006212004524001500140043262900002200124c00000000520055, 0x5620052004212002527430000125e59230000000072007323460052220000, 0x5300621200000000005200421214005300726300622800005300524800000000, 0x16240022000000006300620042530043004412000000520012620000005200, 0x6200421245005500150053350500252300220000000000620052005312250035, 0x52004200630053002272001423001227000000000000000000635200437200, 0x420012222500262300282c29007700270f161a000000000000006400544362, 0x43620052004200630054453500252324723400261e0030220000000000000072, 0x3443004464007323246200520042006372000000000000000000, 0x56300647f007e7c000000007200220062004252005300151200057734000000, 0x12420043005222002300640075587d0000000000000000001523520042221224, 0x156212000500547463006475005500666d005c5d0000000000002472006200, 0x2200230072127324002e0e2c007a0066000000000000000000003524, 0x520053004323420044002212002724002e002d2c74000000, 0x351500052f2c002e2a00000000000042241500430025230022280077002720, 0x55000525001549004c4e0000000000530062005200441400434200260006, 0x4300522300226200642500153400444818000000000042150005252400222600, 0x6200520000000000006200630053421500520043234a007828000000000000, 0x5372006200520074420034240043002200272300060000004323, 0x5200430072220042000000000000443473004362004200635200530022000022, 0x530062])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_208_74 : (checkPacked V1_208 VJ_208 8 128 255 255 254 0x1000000010801 0x1000100010001060000010d040108 (.mk 0 0 [0x240047003400424629730000422f2200000073007200532200422e2a002808, 0x42220000000000000000006400542463006252150044002717004200000052, 0x63006222004200322d000000004263330053006200522e2a0000007300720053, 0x5400446342330043006200520032500000324c006c2c294e73002f23000000, 0x4232246300530072006200520005007b00430039361e0048002b002200000000, 0x3272002500740022330044630053004300620000003200000000000000443300, 0x6200520063433300423200000022000000000000150042050064005400, 0x73004200327200226300620000])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_208_75 : (checkPacked V1_208 VJ_208 8 128 255 255 254 0x3000002010001 0x10001000100010600000101000900 (.mk 0 0 [0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_208_76 : (checkPacked V1_208 VJ_208 8 128 255 255 254 0x1000002410001 0x10001000100010602000101000900 (.mk 0 0 [0x26130000000000000073006300230300082c007a242b00272a002272127c3936, 0x24000000005222000200420066004424004600733f004f0049500030002d2b00, 0x6200442402002200237308007e33000000000000002200024200330025450043, 0x73002353004302006300625800480000000000005300524200430064005400, 0x23000353420044242c220037070000000023002600542473000000, 0x15000574006400544300445200536300734202000000430300420073, 0x54420044532400520000000003220002002300620052737b7d00000000, 0x3420043532300528074000000000000005200536302006276740064037e0000, 0x565d00000000005342002200432303005200026f006a6d000000000073006300, 0x56343230242002224001500547603007352005b006500, 0x23020065006342006254004400595e002d00562400000000532300520000, 0x24002600000000000042004400632300227273290048007800651b0000000000, 0x53005200220200734200430033007213000d007a2a2b00790078, 0x420012005600132400573e0000000000242322000212800044004600260000, 0x2479002529002600000000000043000373003323001300220002425600620000, 0x3000224224700000000000000000000432300031200020042450522002a0075, 0x7c3f000000000000540042430044242300030002225700000000000052442300, 0x252005315006400720000000000000062004212007222002343240002760066, 0x530052220012000242004300272400000000000043000362004222001200, 0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_208_77 : (checkPacked V1_208 VJ_208 8 128 255 255 254 0x101000002010005 0x10001000100010602000101400900 (.mk 0 0 [0x425c0000120002540000000054520053430042787c08000000430272222c13, 0x42000262006400470016066a0000426c7b000000624200527a00001200026300, 0x4202150035000062000002000002000000000000440024005312435200, 0x4c003f7c2b4d007a000000000000001500055200544412000200244300424600, 0x64436200020052420000024a006c00540063007212003800001244000002, 0x44006252005343007222000200421200260624000000420000000000, 0x2228007700470042004600250000423066000002560000422679291600000000, 0x2900762000000000020000000000000000005400442463430200725200532300, 0x26000042000000000022000273520053430000230072002246000042300026, 0x520000000022000200480079004900770062420047005674006400727c4e2c23, 0x5342004300])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_208_78 : (checkPacked V1_208 VJ_208 8 128 255 255 254 0x101000002010001 0x10001000100010602000101400904 (.mk 0 0 [0x22000243004223004750007e7c00252b002d240000422e2c12131635, 0x43004400722c0028002722000000000000240252002200624323004200000000, 0x2523002000000000000000000000636200534202450025006524007333002300, 0x63620053330043005200422200022c007b120072790045007500, 0x53420043002312000222002e000d00287c2c00570047000000, 0x53004342004400462200020025242300260075730033121e15, 0x230673002242006e0064000500440000002400332358002e0048002d2c121b00, 0x730200722900262a00282200000042003300620200000000000200, 0x7200620052000600434512002200484200442a24000002252b002e2c003300, 0x4400732300360043130000000063006252005300134300720042000000000053, 0x1b1f000000000022000212452300002200020000000000520042005400720012, 0x22000200535f0000000000530043130042520054237f002f007e002e7c2c00, 0x7f0574006476007e7900000000000013220002520042005500530072000042, 0x162300262900271337000000004200000000000000420224067313006b6f006c, 0x731300232c7c7400640075007222002e002b2500000000000000024300460062, 0x63730072000000000073006300135200530200720062420000000000000024, 0x43132200020023530062005242004525180000000000530013420043450064, 0x23004202006200520000000000000063])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_208_79 : (checkPacked V1_208 VJ_208 8 128 255 255 254 0x1000002010001 0x10001000100010702000101400900 (.mk 0 0 [0x2505007212032e00000000000003720062004200020012520053430600442f2c, 0x2004200000002004200434500732b4f004c29787c0000000000005342004300, 0x54004700454e00001200022d00000216000f004c7f00000000000300522200, 0x8000d0600001200000000000000002302000300620042002252242512570056, 0x3622200020012000500734200431f005c005753000000004300030052421254, 0x7200620042120022007300030002520075005e006c005b0000000000, 0x43006200520042120200000023000300720062002246002600160002, 0x1500000000000000000042430223007200031200220047004945002529002737, 0x30072420012220023004400000000001252005300034200430035007424, 0x21200000200000000000043222300030052004272006200121537067c0000, 0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_208_80 : (checkPacked V1_208 VJ_208 8 128 255 255 254 0x3000000010009 0x10001000100010600000103000900 (.mk 0 0 [0x620042237a0000000003620042230033787c580000005223003348002e2c1812, 0x6200262700474400230042000003080079000000000000154400431300037200, 0x1500055452004213037f000000001303007363787c0000030000000013000300, 0x42004700660026005300000000234213000300440043560000000000000025, 0x720025130023291500050033002d2c0028000042004400005200000013005272, 0x4300])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_208_81 : (checkPacked V1_208 VJ_208 8 128 255 255 254 0x3000008890001 0x10001000100010600000103000908 (.mk 0 0 [0x2342002200620052005e004e006a00546e007f0068007e72730080030a, 0xb0000222f335800000000000054003400243344720052226873230000220000, 0x522263004200640047570037002e000000002252004200750025240034, 0x43006300530062004649000000630053004352006248000022780000222f0000, 0x6472002463330053004274007c00430000000000003472005222000500740024, 0x62052200253400])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_208_82 : (checkPacked V1_208 VJ_208 8 128 255 255 254 0x3000000890001 0x1000100010001060000010b000908 (.mk 0 0 [0x4d0036160006000053007200620052001203004300420040002e304f00292d2c, 0x247222000000000000000000531300720052220012450065660047006c006b00, 0x133400620024250045460044403d000000000000646200540073004423130003, 0x30000527d4f001e004a0d0006007a0a7b4e2a00000000000053004303005200, 0x520000000000000000000000243300430023536200521500730005741300, 0x43004249004400032e0000000000005224003400621300152500454600440000, 0x530043330003290d0027007626421612000000000000640054720052001262, 0x7929007800030024000000000000000533630003004424003400231300000063, 0x35001500646700001347004a0036002646586200000000000000733300136305, 0x3524073700450000030000030000000000000000442453030063130023250045, 0x7363007e0d8000444d2a0027070e0000000000000023000313003300060015, 0x26270064030000000000431303002444005400520800000000005200000072, 0x73230043330013630052060d000000000043137200520066007700540047, 0x5200000043130023005200000000004300331300236324004405690067000000, 0x33060000527a006a2a000000000000543452004400247263005300430000, 0x331300230053430003005272000535004549640054004400684d, 0x54453720052004800540300470045006300740033430000520000, 0x13620042430053007200520054240003070027004c004b00444d2b29170000, 0x2400000003007263005200420035006200480064005400470000420000000000, 0x13006275004400420015002700000000720042007400620046450044004b0038, 0x4212007200621f17000000000574007273000300130000000043003300520023, 0x5300370054004e16000700440042500000125b2f002d000000730053005200, 0x420000000003421200000000000062433300030022001252])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_208_83 : (checkPacked V1_208 VJ_208 8 128 255 255 254 0x30000000b0001 0x10001000100010600000103800908 (.mk 0 0 [0x470036460026780000037a2a0028621600000062005243004200032e002d2c, 0x2a17000043000000030000000000000500643473006300530043130003230024, 0x426a007a290000000000235200421300650055004757005600540067000335, 0x24230042003400530043006313000378000000234300530003005272000072, 0x27000300000300000000006342005333007200030044005200432400000000, 0x7213007a2a1700000000000073630072007a004a000624470000425700484d, 0x5300370043002500260033060000000000640054735362005200420063004335, 0x53007223000000630053420043006200000000006323000324006200587800, 0x4b0067006200484d0027000042000000000000640054630062000500442473, 0x150044000300422400000000000000004473005363004300720033002313477c, 0x450005])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_208_84 : (checkPacked V1_208 VJ_208 8 128 255 255 254 0x3000000090001 0x10001000100010600000103820908 (.mk 0 0 [0x54004300000000432300030500440034480000230072687035000003624f420a, 0x13030000007200630053000323001343000072000000000072231300036400, 0x1673002800000000630053007200232600162b130000002400720073006323, 0x3400736300036848000000000000006400546333005300720044000515240025, 0x622400037400000043003300236280007500000000230044007205006400, 0x1300030000032862000000000033003554002300620044003464006313000300, 0x240072007300630043230013002507000600340030002d0300000023, 0x4424000000000074006400540044726300530043330023170006002d00302b13, 0x64736305005324002547004417330027000000000000330023726400, 0x1300807b00000000000000720062005224220025362b00262a17030000000000, 0x255400630043006235056400440072360074240026220027, 0x13000000000000000044532200720073240043002f450047005e002500542300, 0x5327004a0008000000000052004300250054005364154600720062222c2a17, 0x237324007222452900302b0027000000000000530043622300720000006243, 0x7200226200632f23730028000000630062004400000000000043006200520033, 0x25004d4f000000620052224e000022800000227d480000000000545200442400, 0x62002247000022430078000000003362002252000000005200052200242d00, 0x566352160006006500550035645400447200054515007424002533, 0x7200520015000524334600000000340052006333002622002400000000000000, 0x2a2c000000000000532200050024740062562300000000000044005300430062, 0x420044630043006223007324002200000000000024726300430062052300227a, 0x7300722200000000002400536200523300237300720000000000005200545300, 0x23])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_208_85 : (checkPacked V1_208 VJ_208 8 128 255 255 254 0x3000000010001 0x10001000100010600000103080908 (.mk 0 0 [0x5562540045005346002523004e5000300026003f0d006822002d2472180007, 0x55250023006200640045160035000000000000000000007500357300630043, 0x720062005222050076237900780000000000060043])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_208_86 : (checkPacked V1_208 VJ_208 8 128 255 255 254 0x10000000b0009 0x10001000100010602000103000900 (.mk 0 0 [0x20044730053005200630043130062422f000000620052020042082a7c2c18, 0x45003900383e0079580000000000000500530054625213002303484e00000000, 0x7e006777000002780079000000000003020022620072003300470026001500, 0x4300422e00000042020062005208002f000002000000000300527200220002, 0x72001f00373f00330029007300000000000003022300640054174200372800, 0x440002004200580064000000000000420300620052220002004815001e0006, 0x2800000000220054005272000200620065000052487c006400007200520062, 0x63330023130003220002002636001600780043004800424f00727c002e002f2c, 0x620052004200020000000000000000000000250053150005520054736200, 0x2300137300034300720042])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_208_87 : (checkPacked V1_208 VJ_208 8 128 255 255 254 0x101000000038009 0x10001000100010602000103080900 (.mk 0 0 [0x2a00531300000000000025000574230003220002002400630043425800483e18, 0x220002002724232c0000000000000052003302000500444200455500222c, 0x62520022000248000000002300030052020022260033440030002d2b13000000, 0x54006216247f00000000000043220002420052162400727e007d7c0000000300, 0x4200520062220002002300240072007700000000000000530200030052426d00, 0x2e0030002f00480044002d242315330000002300020003006200220000000003, 0x5500250005635422000242005245006200357300064e0000220002, 0x293f160000000000006200520254004200440025242300450075000000000000, 0x62004200580057002724000000000000004342004423007222000200472a0026, 0x2273231500000023000353006200527d007e7c00000000000023000353444300, 0x231f000000000000002603002373007a00382400272a00000000002500052400, 0x225300632300434200442b2a002724400000000000000025152400720022297c, 0x500240064004422230043426000470070000000000000000000545200, 0x352500150005730063005352220023007400720000])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_208_88 : (checkPacked V1_208 VJ_208 8 128 255 255 254 0x101000040030009 0x10001000100010602000103088900 (.mk 0 0 [0x420073002300722a00280063006200002200027a3c13002e7c2c0033, 0x230062522444004200292200260072])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_208_89 : (checkPacked V1_208 VJ_208 8 128 255 255 254 0x10100000003000b 0x10001000100010602000143088900 (.mk 0 0 [0x56403007300334300232524006300454644002e002d2a6f62, 0x300242a7000000000000000152473630053332300130003684b004d44000000, 0x330003003500430056005b005400000000000025001505007400646300432300, 0x530013000323003300464a00573700270000230003002400000013, 0x6324004300425200730074005300080037170075152c7b2a1333, 0x2d002e2a0000000000000063420054004400150025232400270075732a000000, 0x6352005300434203007a2c00737b00742413004800464d000000034227153e00, 0x5453005200432345034200442400000000000000000044, 0x154200454300230044160000524f0000524a00000000000300524342133c4d00, 0x24004200000000000000130052])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_208_90 : (checkPacked V1_208 VJ_208 8 128 255 255 254 0x101000000030009 0x10001000100010602000143088902 (.mk 0 0 [0x244300630042000500625500531500227200730074000800752c7b2a1333, 0x5636254520044004200460026007522002524730053231500000000000000, 0x420053740064005400440075002524230000000000000000000055, 0x6900000000545300520047070003800000005300130300620052760045791635, 0x440073004647775e0059005700625a0000000003430042005323002252000022, 0x6200227274000000420043230062005200227d000000001342000000000053, 0x760000226f00666d7b0000006200520042227e00000000420043005203007323, 0x24130000220000000000000024132203534300620042000000240073230026, 0x24002500000000000000004200434500252422032c2b00000000004200432322, 0x300135324420044005822002500280026361d1500000000535200430046, 0x634200530043052322002579002629002807031e0000000000, 0x5300620052804000000000000000247200425200777300630053004300782300, 0x2500050064242300224200440026290028087038200000000003002272, 0x2e002d2c13000022002a00000000000000005423420044240300135300000000, 0x300000000000000007200420022520053006216007600757900742a00272400, 0x630062524300722200422b2a0030002f002d003c000043007200420724002e23, 0x5276793820003e000000000052220042004600763600000000000000004400, 0x250523520022244200447400640075290028080000004200432300130062, 0x282c000000000000000000544300234200445300620052162400000000000000, 0x220024520055257400647c00])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_208_91 : (checkPacked V1_208 VJ_208 8 128 255 255 254 0x1000000030009 0x10001000100010702000103080900 (.mk 0 0 [0x52227d7c180000000000420073002300722c00630062007a007900747b2a1f, 0x42160072002724002f002800730f002e002d2c000000005342004300720062, 0x2400000000430023007200422200247400640002000000000000005203220002, 0x3020022000500454300420048002546007800262900280000002800270074, 0x155223])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_208_92 : (checkPacked V1_208 VJ_208 8 128 255 255 254 0x1000080030001 0x10001000100010602000103000908 (.mk 0 0 [0x20023005242007400437700670062167375000023006200520022720f793c, 0x5b556370006000000000220002002600680025292334130b00000000000022, 0x2500282300000000635200532200020023000000000000004322002300026c52, 0x63520053001343230042002600252908002800622c00000042002700, 0x52240005220002004500444300420025460030002629002800000000, 0x292b002700000000000003005242020005004400247463006200640054000000, 0x62005249000000000000730200630013530003007200625223004300423e45, 0x42002300220046002d2c0f00000000003400240073530063004313020072, 0x300002200020000000000430033000300722200020042240034003547002800, 0x53230016000615130003020000000000004202002474007300442300331300, 0x52])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_208_93 : (checkPacked V1_208 VJ_208 8 128 255 255 254 0x1000000834003 0x10001000100010602000183000908 (.mk 0 0 [0x4255005300650005132e0d7c00000000004323130003006200524400422d2c, 0x43230013033400240063004265005400550052080000000000004424430062, 0x35002425484e000000000043230013030024005400736c6200000000000044, 0x3003d0000000000136353000300426400431558000023000352000000230003, 0x43000003002300426c00000000006300530043130023420035003666004600, 0x59006a00520078003300000000420056004600442613005200004200350015, 0x43230052004200000000000000004434002400622300420003630073135a, 0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_208_94 : (checkPacked V1_208 VJ_208 8 128 255 255 254 0x1000000830003 0x10001000100010602000183004908 (.mk 0 0 [0x13560049004d4676580000000000053413007400240033530073660000037062, 0x553525001500054413003300235327002400476700260063004800000023, 0x64005700360075606d005d005900000043230013000000130300000000000000, 0xd002d2c00480055580038080000000000000000432300031300335405007400, 0x3300230003130042000000034200000000004333000313002300424665, 0x2a03000000000052000000004333130003002300420d007a7c6f006e002d2c00, 0x7d0000000024005213426c000042737c0000005300434200527a2c002e3d002d, 0x43004424230013520058005363000000000000000653004342131500755a0052, 0x4300524200440024006313002300002400520042000000000000420054, 0x24130033253600452a29003800284800000045000524000000005213004200, 0x55007e001e796900156858000000520000000000000000544352005323, 0x25550043454f002e6e00000000630053002342435f6000700015005e666900, 0x6a29002400000043003313002342000013000000000000000053230013330042, 0x33005500430000420023575b00270000000000130067002600575a00496300, 0x421613007b00262a0038660076002575002e6e69000000000000241300235342, 0x34002442330023735200531300000000000000004323002444005200, 0x35053453234200240075004474631300737e002e002d2a002565000000, 0x29000000000034007300422300240052662c00150d0574000000000000000000, 0x78000000000000000000630023524243005300337566007600257900260015, 0x600750053430013004535157352422400257929, 0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_208_95 : (checkPacked V1_208 VJ_208 8 128 255 255 254 0x1000000830005 0x1000100010001060200018300090a (.mk 0 0 [0x7222d000042737c0000000024534200620052004300480072000800342e2c, 0x5242074d0030001e001f132f0000000000003462004300421300540052006815, 0x5443005242000000004200156500050054250064006324004400000043006200, 0x3800360017350063005253005700540068070000005200000000005362006400, 0x62007200636500260008006400540e004c00474e2a1300000000220023004800, 0x6252003400244300440042000000000052420022240053000000000024530022, 0x5322520043230042627980007f0000000015000500640054005300, 0x44247242002200640062530043000042545a0000225223004c00, 0x1600000000340043007200422200241300730063580008006800000042000042, 0x522200426850000000450005240073267c0000000000543422002400620052, 0x23001343007200622200240054005200420000])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_208_96 : (checkPacked V1_208 VJ_208 8 128 255 255 254 0x1000000830001 0x1000100010001060200018300090e (.mk 0 0 [0x130052002200000000000023130042452c002d004800082a002575002e6e68, 0x4222000500130007350025003358000000002223520053003348000800, 0x44005200450025532300247472007300262a0017070000000022002313421500, 0x7200520042005500130045050d00000000000000000000060055355434002200, 0x224574520054005300430000002300130072004222002500000023, 0x2200736200534300332300000000000062350500332300252245001e00154858, 0x56175700000000003313220023007200440063005300624225355e0000000000, 0x4524001500056500000000000023001300720042222c00242b0077003700, 0x4d002d007a7c2c55080000000000226223004400635300430000130042002200, 0x621600060f004d0043002f002e233400000000000000006233134200230022, 0x7343000000000062530043331300720042000000000000001372220042640044, 0x421363390000000053001300422c004323383e00000000000013420022726400, 0x424f4300000000006300720053004300620046425547004433000000006200, 0x63007200420053006222002313004a004546000000005322002362, 0x420053330072001323006200000013007200420022626700434e7f6f002d5d00, 0x62220042050025005300132369003663006a6d0000000022000000000063, 0x35050025000734002e7e00000000001342002200530065004423720000000000, 0x6400450062005272000000132300000000000062006300530043521323007200, 0x452a2900000000002313622200006200630043807d00000000222300360074, 0x34002473223300130053006255230052160000222b002d0000624c0059, 0x7333005300430013630062000b0045160006000000002313220000000000, 0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_208_97 : (checkPacked V1_208 VJ_208 8 128 255 255 254 0x2001000000030001 0x10001000100010602000183800908 (.mk 0 0 [0x430042460072222a00000000520002005300624200432400221f13002e002d2c, 0x7a00000000000000444300535200542800481700464203000000450025000300, 0x52720f78000000000000003473420043007262006300530075740024000223, 0x46160000000073620042006352005300430600000000630053420043230062, 0x2000000000000004400234273007400430033020025750005006200650008, 0x2a0028000000420000000000000206007600620067005e7000540a6079004800, 0x24230200720042480058007a002f007e])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_208_98 : (checkPacked V1_208 VJ_208 8 128 255 255 254 0x9000000030001 0x10001000100012602000183800908 (.mk 0 0 [0x74001315007500537300432300504e1d007a0044000300722c220002002e2a, 0x4222000300020000420000000053420043230003007200620052000000000000, 0x7300530013007200])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_208_99 : (checkPacked V1_208 VJ_208 8 128 255 255 254 0x1000000030003 0x1000100010001260a000183800908 (.mk 0 0 [0x450024004342440046261600060a0005152e003c002d2c00302b, 0x4500051542002555006452005428006d0074004800464d2a0000, 0x2300420000000000550045006300531500050074420043006452005400000042, 0x5203430033])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_208_100 : (checkPacked V1_208 VJ_208 8 128 255 255 254 0x1000000030001 0x1000100010001260a00018380090a (.mk 0 0 [0x72221f0080002e00487e00000042223000000042007200522200237d7c2b03, 0x2500050072227407130000000000000053422422003515004345002500000024, 0x6200524200000000005400434200442400631500050026002500722200000000, 0x550005007222003545002f150000720022070a00004225000000530043007200, 0x2200000000007300635200534300620042002322000000000024004352004200, 0x6800504800000000004216002400471700732300130072000042002200230000, 0x25154c0000000000003300230072004405240073004300620022424500640025, 0x630043134200522235004424002d732c7c00000000520024004300722200, 0x6313800000000000000000234200222600160046366200750005130000000000, 0x222908160000000053220023006242005275000e150000000042000500456400, 0x5226004636000600000000000000004323003313006200524200442400, 0x4200434500000000004300625200420053732400722f003000252b17133c0000, 0x72004222002e000e002500732b7e7900000000000000006300235322003515, 0x6740000620052807600000023007200222c0f00000000000024006300236243, 0x52422423002226001556007500780028080a0000000000232200242b00, 0x57060075000000000023007200522200242700365600780028080000000000, 0x4200432300722200247400000000005300624200430072005200550015560046, 0x42000600453500050025240022290078002873230000000000000054004453, 0x521600760078007400081328000000130072222d2c00000000000000005243, 0x254200440043260006000533132f0000000000000053004342230033720062, 0x7300530072222300130007274a3300252b0016360043004200000000000035, 0x22620064002300072400000000000000000000440024006362])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_208_101 : (checkPacked V1_208 VJ_208 8 128 255 255 254 0x1000000010001 0x10001000100010602000103020900 (.mk 0 0 [0x260053232238087a001f000000000000455400244472006200520042007e2215, 0x72006200520042007323220000000000002472006200520042730025007600, 0x73005372006200742423000000])).1 = true := by decide +kernel
private theorem cert_208 : NodeRefuted V1_208 VJ_208 IR_208 IB_208 :=
  (branchNode_ok (R := IR_208) (B := IB_208) (R1 := 0x1000000010101) (B1 := 0x10001000100010000000100000100) ⟨0, by decide⟩ ⟨8, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x1000000010101) (B := 0x10001000100010000000100000000) (R1 := 0x1000001010101) (B1 := 0x10001000100010000000101000000) ⟨1, by decide⟩ ⟨8, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_208_0) (branchNode_ok (R := 0x1000000010101) (B := 0x10001000100010000000101000000) (R1 := 0x1000008010101) (B1 := 0x10001000100010000000109000000) ⟨1, by decide⟩ ⟨11, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_208_1) (branchNode_ok (R := 0x1000000010101) (B := 0x10001000100010000000109000000) (R1 := 0x201000000010101) (B1 := 0x10001000100010200000109000000) ⟨3, by decide⟩ ⟨9, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x201000000010101) (B := 0x10001000100010000000109000000) (R1 := 0x241000000010101) (B1 := 0x10001000100010040000109000000) ⟨3, by decide⟩ ⟨6, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x241000000010101) (B := 0x10001000100010000000109000000) (R1 := 0x241000040010101) (B1 := 0x10001000100010000000149000000) ⟨1, by decide⟩ ⟨14, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_208_2) (branchNode_ok (R := 0x241000000010101) (B := 0x10001000100010000000149000000) (R1 := 0x241000000810101) (B1 := 0x10001000100010000000149800000) ⟨1, by decide⟩ ⟨7, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_208_3) (leafNode_ok raw_208_4))) (branchNode_ok (R := 0x201000000010101) (B := 0x10001000100010040000109000000) (R1 := 0x201000000012101) (B1 := 0x10001000100010040000109002000) ⟨0, by decide⟩ ⟨13, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_208_5) (branchNode_ok (R := 0x201000000010101) (B := 0x10001000100010040000109002000) (R1 := 0x201000000810101) (B1 := 0x10001000100010040000109802000) ⟨1, by decide⟩ ⟨7, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_208_6) (leafNode_ok raw_208_7)))) (branchNode_ok (R := 0x1000000010101) (B := 0x10001000100010200000109000000) (R1 := 0x5000000010101) (B1 := 0x10001000100010204000109000000) ⟨3, by decide⟩ ⟨2, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x5000000010101) (B := 0x10001000100010200000109000000) (R1 := 0x5000000090101) (B1 := 0x10001000100010200000109080000) ⟨1, by decide⟩ ⟨3, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_208_8) (branchNode_ok (R := 0x5000000010101) (B := 0x10001000100010200000109080000) (R1 := 0x45000000010101) (B1 := 0x10001000100010240000109080000) ⟨3, by decide⟩ ⟨6, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_208_9) (branchNode_ok (R := 0x5000000010101) (B := 0x10001000100010240000109080000) (R1 := 0x5000000030101) (B1 := 0x100010001000102400001090a0000) ⟨1, by decide⟩ ⟨1, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x5000000030101) (B := 0x10001000100010240000109080000) (R1 := 0x5000020030101) (B1 := 0x10001000100010240000129080000) ⟨1, by decide⟩ ⟨13, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_208_10) (leafNode_ok raw_208_11)) (leafNode_ok raw_208_12)))) (branchNode_ok (R := 0x1000000010101) (B := 0x10001000100010204000109000000) (R1 := 0x1000004010101) (B1 := 0x1000100010001020400010d000000) ⟨1, by decide⟩ ⟨10, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_208_13) (branchNode_ok (R := 0x1000000010101) (B := 0x1000100010001020400010d000000) (R1 := 0x1000002010101) (B1 := 0x1000100010001020400010f000000) ⟨1, by decide⟩ ⟨9, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x1000002010101) (B := 0x1000100010001020400010d000000) (R1 := 0x9000002010101) (B1 := 0x1000100010001020c00010d000000) ⟨3, by decide⟩ ⟨3, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x9000002010101) (B := 0x1000100010001020400010d000000) (R1 := 0x80009000002010101) (B1 := 0x1000100010009020400010d000000) ⟨4, by decide⟩ ⟨3, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_208_14) (leafNode_ok raw_208_15)) (leafNode_ok raw_208_16)) (branchNode_ok (R := 0x1000000010101) (B := 0x1000100010001020400010f000000) (R1 := 0x1000080010101) (B1 := 0x1000100010001020400018f000000) ⟨1, by decide⟩ ⟨15, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_208_17) (branchNode_ok (R := 0x1000000010101) (B := 0x1000100010001020400018f000000) (R1 := 0x1000000012101) (B1 := 0x1000100010001020400018f002000) ⟨0, by decide⟩ ⟨13, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_208_18) (branchNode_ok (R := 0x1000000010101) (B := 0x1000100010001020400018f002000) (R1 := 0x3000000010101) (B1 := 0x1000100010001020600018f002000) ⟨3, by decide⟩ ⟨1, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_208_19) (branchNode_ok (R := 0x1000000010101) (B := 0x1000100010001020600018f002000) (R1 := 0x9000000010101) (B1 := 0x1000100010001020e00018f002000) ⟨3, by decide⟩ ⟨3, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_208_20) (branchNode_ok (R := 0x1000000010101) (B := 0x1000100010001020e00018f002000) (R1 := 0x1000000090101) (B1 := 0x1000100010001020e00018f082000) ⟨1, by decide⟩ ⟨3, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_208_21) (leafNode_ok raw_208_22)))))))))))) (branchNode_ok (R := 0x1000000010001) (B := 0x10001000100010000000100000100) (R1 := 0x201000000010001) (B1 := 0x10001000100010200000100000100) ⟨3, by decide⟩ ⟨9, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x201000000010001) (B := 0x10001000100010000000100000100) (R1 := 0x201000002010001) (B1 := 0x10001000100010000000102000100) ⟨1, by decide⟩ ⟨9, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_208_23) (branchNode_ok (R := 0x201000000010001) (B := 0x10001000100010000000102000100) (R1 := 0x201000004010001) (B1 := 0x10001000100010000000106000100) ⟨1, by decide⟩ ⟨10, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_208_24) (branchNode_ok (R := 0x201000000010001) (B := 0x10001000100010000000106000100) (R1 := 0x201000000030001) (B1 := 0x10001000100010000000106020100) ⟨1, by decide⟩ ⟨1, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x201000000030001) (B := 0x10001000100010000000106000100) (R1 := 0x241000000030001) (B1 := 0x10001000100010040000106000100) ⟨3, by decide⟩ ⟨6, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x241000000030001) (B := 0x10001000100010000000106000100) (R1 := 0x641000000030001) (B1 := 0x10001000100010400000106000100) ⟨3, by decide⟩ ⟨10, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_208_25) (leafNode_ok raw_208_26)) (branchNode_ok (R := 0x201000000030001) (B := 0x10001000100010040000106000100) (R1 := 0x201000000030003) (B1 := 0x10001000100010040000106000102) ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_208_27) (branchNode_ok (R := 0x201000000030001) (B := 0x10001000100010040000106000102) (R1 := 0x201000000030005) (B1 := 0x10001000100010040000106000106) ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_208_28) (branchNode_ok (R := 0x201000000030001) (B := 0x10001000100010040000106000106) (R1 := 0x201000000070001) (B1 := 0x10001000100010040000106040106) ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_208_29) (leafNode_ok raw_208_30))))) (branchNode_ok (R := 0x201000000010001) (B := 0x10001000100010000000106020100) (R1 := 0x201000000010003) (B1 := 0x10001000100010000000106020102) ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x201000000010003) (B := 0x10001000100010000000106020100) (R1 := 0x201000000010403) (B1 := 0x10001000100010000000106020500) ⟨0, by decide⟩ ⟨10, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x201000000010403) (B := 0x10001000100010000000106020100) (R1 := 0x241000000010403) (B1 := 0x10001000100010040000106020100) ⟨3, by decide⟩ ⟨6, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_208_31) (leafNode_ok raw_208_32)) (branchNode_ok (R := 0x201000000010003) (B := 0x10001000100010000000106020500) (R1 := 0x201000000018003) (B1 := 0x10001000100010000000106028500) ⟨0, by decide⟩ ⟨15, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_208_33) (branchNode_ok (R := 0x201000000010003) (B := 0x10001000100010000000106028500) (R1 := 0x205000000010003) (B1 := 0x10001000100010004000106028500) ⟨3, by decide⟩ ⟨2, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_208_34) (branchNode_ok (R := 0x201000000010003) (B := 0x10001000100010004000106028500) (R1 := 0x201000000090003) (B1 := 0x100010001000100040001060a8500) ⟨1, by decide⟩ ⟨3, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x201000000090003) (B := 0x10001000100010004000106028500) (R1 := 0x201000000890003) (B1 := 0x10001000100010004000106828500) ⟨1, by decide⟩ ⟨7, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_208_35) (branchNode_ok (R := 0x201000000090003) (B := 0x10001000100010004000106828500) (R1 := 0x20100000009000b) (B1 := 0x10001000100010004000106828508) ⟨0, by decide⟩ ⟨3, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_208_36) (branchNode_ok (R := 0x201000000090003) (B := 0x10001000100010004000106828508) (R1 := 0x201000000090013) (B1 := 0x10001000100010004000106828518) ⟨0, by decide⟩ ⟨4, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_208_37) (leafNode_ok raw_208_38)))) (leafNode_ok raw_208_39))))) (leafNode_ok raw_208_40))))) (branchNode_ok (R := 0x1000000010001) (B := 0x10001000100010200000100000100) (R1 := 0x401000000010001) (B1 := 0x10001000100010600000100000100) ⟨3, by decide⟩ ⟨10, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x401000000010001) (B := 0x10001000100010200000100000100) (R1 := 0x401000004010001) (B1 := 0x10001000100010200000104000100) ⟨1, by decide⟩ ⟨10, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_208_41) (branchNode_ok (R := 0x401000000010001) (B := 0x10001000100010200000104000100) (R1 := 0x401000002010001) (B1 := 0x10001000100010200000106000100) ⟨1, by decide⟩ ⟨9, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_208_42) (branchNode_ok (R := 0x401000000010001) (B := 0x10001000100010200000106000100) (R1 := 0x401000000010801) (B1 := 0x10001000100010200000106000900) ⟨0, by decide⟩ ⟨11, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_208_43) (branchNode_ok (R := 0x401000000010001) (B := 0x10001000100010200000106000900) (R1 := 0x401000008010001) (B1 := 0x1000100010001020000010e000900) ⟨1, by decide⟩ ⟨11, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_208_44) (branchNode_ok (R := 0x401000000010001) (B := 0x1000100010001020000010e000900) (R1 := 0x403000000010001) (B1 := 0x1000100010001020200010e000900) ⟨3, by decide⟩ ⟨1, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x403000000010001) (B := 0x1000100010001020000010e000900) (R1 := 0x403000000030001) (B1 := 0x1000100010001020000010e020900) ⟨1, by decide⟩ ⟨1, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_208_45) (leafNode_ok raw_208_46)) (branchNode_ok (R := 0x401000000010001) (B := 0x1000100010001020200010e000900) (R1 := 0x401000000050001) (B1 := 0x1000100010001020200010e040900) ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x401000000050001) (B := 0x1000100010001020200010e000900) (R1 := 0x401000000450001) (B1 := 0x1000100010001020200010e400900) ⟨1, by decide⟩ ⟨6, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x401000000450001) (B := 0x1000100010001020200010e000900) (R1 := 0x1401000000450001) (B1 := 0x1000100010001120200010e000900) ⟨3, by decide⟩ ⟨12, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_208_47) (branchNode_ok (R := 0x401000000450001) (B := 0x1000100010001120200010e000900) (R1 := 0x401000000450005) (B1 := 0x1000100010001120200010e000904) ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_208_48) (branchNode_ok (R := 0x401000000450001) (B := 0x1000100010001120200010e000904) (R1 := 0x401000000450041) (B1 := 0x1000100010001120200010e000944) ⟨0, by decide⟩ ⟨6, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_208_49) (leafNode_ok raw_208_50)))) (branchNode_ok (R := 0x401000000050001) (B := 0x1000100010001020200010e400900) (R1 := 0x401000000050021) (B1 := 0x1000100010001020200010e400920) ⟨0, by decide⟩ ⟨5, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_208_51) (leafNode_ok raw_208_52))) (leafNode_ok raw_208_53))))))) (branchNode_ok (R := 0x1000000010001) (B := 0x10001000100010600000100000100) (R1 := 0x1000001010001) (B1 := 0x10001000100010600000101000100) ⟨1, by decide⟩ ⟨8, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x1000001010001) (B := 0x10001000100010600000100000100) (R1 := 0x1000001010009) (B1 := 0x10001000100010600000100000108) ⟨0, by decide⟩ ⟨3, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_208_54) (branchNode_ok (R := 0x1000001010001) (B := 0x10001000100010600000100000108) (R1 := 0x1000001010201) (B1 := 0x10001000100010600000100000308) ⟨0, by decide⟩ ⟨9, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x1000001010201) (B := 0x10001000100010600000100000108) (R1 := 0x8001000001010201) (B1 := 0x10001000100018600000100000108) ⟨3, by decide⟩ ⟨15, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_208_55) (branchNode_ok (R := 0x1000001010201) (B := 0x10001000100018600000100000108) (R1 := 0x1000021010201) (B1 := 0x10001000100018600000120000108) ⟨1, by decide⟩ ⟨13, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_208_56) (branchNode_ok (R := 0x1000001010201) (B := 0x10001000100018600000120000108) (R1 := 0x1000001010601) (B1 := 0x10001000100018600000120000508) ⟨0, by decide⟩ ⟨10, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x1000001010601) (B := 0x10001000100018600000120000108) (R1 := 0x1000001090601) (B1 := 0x10001000100018600000120080108) ⟨1, by decide⟩ ⟨3, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x1000001090601) (B := 0x10001000100018600000120000108) (R1 := 0x1000001890601) (B1 := 0x10001000100018600000120800108) ⟨1, by decide⟩ ⟨7, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_208_57) (leafNode_ok raw_208_58)) (leafNode_ok raw_208_59)) (leafNode_ok raw_208_60)))) (leafNode_ok raw_208_61))) (branchNode_ok (R := 0x1000000010001) (B := 0x10001000100010600000101000100) (R1 := 0x1000000010801) (B1 := 0x10001000100010600000101000900) ⟨0, by decide⟩ ⟨11, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x1000000010801) (B := 0x10001000100010600000101000100) (R1 := 0x1000008010801) (B1 := 0x10001000100010600000109000100) ⟨1, by decide⟩ ⟨11, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_208_62) (branchNode_ok (R := 0x1000000010801) (B := 0x10001000100010600000109000100) (R1 := 0x1000004010801) (B1 := 0x1000100010001060000010d000100) ⟨1, by decide⟩ ⟨10, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_208_63) (branchNode_ok (R := 0x1000000010801) (B := 0x1000100010001060000010d000100) (R1 := 0x1000000010809) (B1 := 0x1000100010001060000010d000108) ⟨0, by decide⟩ ⟨3, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x1000000010809) (B := 0x1000100010001060000010d000100) (R1 := 0x1000000090809) (B1 := 0x1000100010001060000010d080100) ⟨1, by decide⟩ ⟨3, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_208_64) (leafNode_ok raw_208_65)) (branchNode_ok (R := 0x1000000010801) (B := 0x1000100010001060000010d000108) (R1 := 0x1000000050801) (B1 := 0x1000100010001060000010d040108) ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x1000000050801) (B := 0x1000100010001060000010d000108) (R1 := 0x1000000450801) (B1 := 0x1000100010001060000010d400108) ⟨1, by decide⟩ ⟨6, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x1000000450801) (B := 0x1000100010001060000010d000108) (R1 := 0x10000004d0801) (B1 := 0x1000100010001060000010d080108) ⟨1, by decide⟩ ⟨3, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_208_66) (leafNode_ok raw_208_67)) (branchNode_ok (R := 0x1000000050801) (B := 0x1000100010001060000010d400108) (R1 := 0x4001000000050801) (B1 := 0x1000100010001460000010d400108) ⟨3, by decide⟩ ⟨14, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_208_68) (branchNode_ok (R := 0x1000000050801) (B := 0x1000100010001460000010d400108) (R1 := 0x5000000050801) (B1 := 0x1000100010001460400010d400108) ⟨3, by decide⟩ ⟨2, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_208_69) (branchNode_ok (R := 0x1000000050801) (B := 0x1000100010001460400010d400108) (R1 := 0x400001000000050801) (B1 := 0x1000100010041460400010d400108) ⟨4, by decide⟩ ⟨6, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_208_70) (branchNode_ok (R := 0x1000000050801) (B := 0x1000100010041460400010d400108) (R1 := 0x1000000050881) (B1 := 0x1000100010041460400010d400188) ⟨0, by decide⟩ ⟨7, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_208_71) (branchNode_ok (R := 0x1000000050801) (B := 0x1000100010041460400010d400188) (R1 := 0x8001000000050801) (B1 := 0x1000100010041c60400010d400188) ⟨3, by decide⟩ ⟨15, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_208_72) (leafNode_ok raw_208_73))))))) (leafNode_ok raw_208_74))))) (branchNode_ok (R := 0x1000000010001) (B := 0x10001000100010600000101000900) (R1 := 0x1000002010001) (B1 := 0x10001000100010600000103000900) ⟨1, by decide⟩ ⟨9, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x1000002010001) (B := 0x10001000100010600000101000900) (R1 := 0x3000002010001) (B1 := 0x10001000100010602000101000900) ⟨3, by decide⟩ ⟨1, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_208_75) (branchNode_ok (R := 0x1000002010001) (B := 0x10001000100010602000101000900) (R1 := 0x1000002410001) (B1 := 0x10001000100010602000101400900) ⟨1, by decide⟩ ⟨6, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_208_76) (branchNode_ok (R := 0x1000002010001) (B := 0x10001000100010602000101400900) (R1 := 0x101000002010001) (B1 := 0x10001000100010702000101400900) ⟨3, by decide⟩ ⟨8, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x101000002010001) (B := 0x10001000100010602000101400900) (R1 := 0x101000002010005) (B1 := 0x10001000100010602000101400904) ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_208_77) (leafNode_ok raw_208_78)) (leafNode_ok raw_208_79)))) (branchNode_ok (R := 0x1000000010001) (B := 0x10001000100010600000103000900) (R1 := 0x3000000010001) (B1 := 0x10001000100010602000103000900) ⟨3, by decide⟩ ⟨1, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x3000000010001) (B := 0x10001000100010600000103000900) (R1 := 0x3000000010009) (B1 := 0x10001000100010600000103000908) ⟨0, by decide⟩ ⟨3, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_208_80) (branchNode_ok (R := 0x3000000010001) (B := 0x10001000100010600000103000908) (R1 := 0x3000000090001) (B1 := 0x10001000100010600000103080908) ⟨1, by decide⟩ ⟨3, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x3000000090001) (B := 0x10001000100010600000103000908) (R1 := 0x3000000890001) (B1 := 0x10001000100010600000103800908) ⟨1, by decide⟩ ⟨7, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x3000000890001) (B := 0x10001000100010600000103000908) (R1 := 0x3000008890001) (B1 := 0x1000100010001060000010b000908) ⟨1, by decide⟩ ⟨11, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_208_81) (leafNode_ok raw_208_82)) (branchNode_ok (R := 0x3000000090001) (B := 0x10001000100010600000103800908) (R1 := 0x30000000b0001) (B1 := 0x10001000100010600000103820908) ⟨1, by decide⟩ ⟨1, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_208_83) (leafNode_ok raw_208_84))) (leafNode_ok raw_208_85))) (branchNode_ok (R := 0x1000000010001) (B := 0x10001000100010602000103000900) (R1 := 0x1000000030001) (B1 := 0x10001000100010602000103020900) ⟨1, by decide⟩ ⟨1, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x1000000030001) (B := 0x10001000100010602000103000900) (R1 := 0x1000000030009) (B1 := 0x10001000100010602000103000908) ⟨0, by decide⟩ ⟨3, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x1000000030009) (B := 0x10001000100010602000103000900) (R1 := 0x10000000b0009) (B1 := 0x10001000100010602000103080900) ⟨1, by decide⟩ ⟨3, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_208_86) (branchNode_ok (R := 0x1000000030009) (B := 0x10001000100010602000103080900) (R1 := 0x101000000030009) (B1 := 0x10001000100010702000103080900) ⟨3, by decide⟩ ⟨8, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x101000000030009) (B := 0x10001000100010602000103080900) (R1 := 0x101000000038009) (B1 := 0x10001000100010602000103088900) ⟨0, by decide⟩ ⟨15, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_208_87) (branchNode_ok (R := 0x101000000030009) (B := 0x10001000100010602000103088900) (R1 := 0x101000040030009) (B1 := 0x10001000100010602000143088900) ⟨1, by decide⟩ ⟨14, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_208_88) (branchNode_ok (R := 0x101000000030009) (B := 0x10001000100010602000143088900) (R1 := 0x10100000003000b) (B1 := 0x10001000100010602000143088902) ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_208_89) (leafNode_ok raw_208_90)))) (leafNode_ok raw_208_91))) (branchNode_ok (R := 0x1000000030001) (B := 0x10001000100010602000103000908) (R1 := 0x1000080030001) (B1 := 0x10001000100010602000183000908) ⟨1, by decide⟩ ⟨15, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_208_92) (branchNode_ok (R := 0x1000000030001) (B := 0x10001000100010602000183000908) (R1 := 0x1000000830001) (B1 := 0x10001000100010602000183800908) ⟨1, by decide⟩ ⟨7, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x1000000830001) (B := 0x10001000100010602000183000908) (R1 := 0x1000000830003) (B1 := 0x1000100010001060200018300090a) ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x1000000830003) (B := 0x10001000100010602000183000908) (R1 := 0x1000000834003) (B1 := 0x10001000100010602000183004908) ⟨0, by decide⟩ ⟨14, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_208_93) (leafNode_ok raw_208_94)) (branchNode_ok (R := 0x1000000830001) (B := 0x1000100010001060200018300090a) (R1 := 0x1000000830005) (B1 := 0x1000100010001060200018300090e) ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_208_95) (leafNode_ok raw_208_96))) (branchNode_ok (R := 0x1000000030001) (B := 0x10001000100010602000183800908) (R1 := 0x2001000000030001) (B1 := 0x10001000100012602000183800908) ⟨3, by decide⟩ ⟨13, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_208_97) (branchNode_ok (R := 0x1000000030001) (B := 0x10001000100012602000183800908) (R1 := 0x9000000030001) (B1 := 0x1000100010001260a000183800908) ⟨3, by decide⟩ ⟨3, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_208_98) (branchNode_ok (R := 0x1000000030001) (B := 0x1000100010001260a000183800908) (R1 := 0x1000000030003) (B1 := 0x1000100010001260a00018380090a) ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_208_99) (leafNode_ok raw_208_100))))))) (leafNode_ok raw_208_101)))))))))

private def V1_224 : Nat := 0x105551557007715110777377f000000000f771511000000001f775511
private def VJ_224 : Nat := 0x105551557007737770777377f00013f7f0f7f3f7f017f3f7f1f7f7fff
private def IR_224 : Nat := 0x100010001
private def IB_224 : Nat := 0x10001000100010001000000000000
private theorem meta_224 : checkColMeta 224 V1_224 VJ_224 IR_224 IB_224 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_224_0 : (checkPacked V1_224 VJ_224 8 128 255 255 254 0x300030001 0x10001000100010001000000000000 (.mk 0 0 [0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_224_1 : (checkPacked V1_224 VJ_224 8 128 255 255 254 0x302010001 0x10001000100010001000000020000 (.mk 0 0 [0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_224_2 : (checkPacked V1_224 VJ_224 8 128 255 255 254 0xb08010009 0x10001000100010001000002020000 (.mk 0 0 [0x720023001e007d79000000320055004500423a0052003800721d0600302008, 0x3362007232004400520042003800540037007515000000000043006200523233, 0x4200530054740043000333006200327a0052007800640072000000004300, 0x4200351523380063000042540044000023004300620072005237730074000000, 0x52002373003300321d00000000520042330043000000000000056200520053, 0x6200532500523200003254006400770034100000000000006442005400625343, 0x500740052425517001600351500530075037300430000000000006303004333, 0x327300720003003d00007300720062060040001e390000000000000000, 0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_224_3 : (checkPacked V1_224 VJ_224 8 128 255 255 254 0x30c010009 0x10001000100010001000802020000 (.mk 0 0 [0x4473006342330032392d5f004f00371f000000530043006200523200347f2f, 0x7300630053030032390072000052180000330032000000000000000000543462, 0x54005242440053730063401000000000000000440062005242150034, 0x5800000073006353005200423d0000430003007200526f342d0000323e3300, 0x4200000000000000007342003200630052007236004600160064034d680062, 0x2608000000004432005200420066005373006300720f00000053007200620052, 0x70000000000347300633200330072004200363a004800760055005400520038, 0x2500053200006242000000000025000500423473006333005200324700540037, 0x1555003736003500537300633300320000000000350005004473006352330000, 0x330034004f730063007239007700540037260000000000000000540042340025, 0x320053004300620058003707006d007b730063007279050000000000440053, 0x62550016005300377300633300323900350000000000000054004200443433, 0x34])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_224_4 : (checkPacked V1_224 VJ_224 8 128 255 255 254 0x2000308010089 0x10001000100010001000806020000 (.mk 0 0 [0x230006260045440033350000625503002f3f0000001500140005034800361858, 0x54414006200734333030023270000625567000000000000007200621400, 0x2355000000000000000300720523003335440045463d3a2a00000000000000, 0x4a00000000000044345333030023006236000062480000000043620044006333, 0x5e4f004c0000000000000000006233234544355300340043003e004d5d005c00, 0x431437440000623600000034007343483a005500000062000026000644000062, 0x500541400734300630053030072006252002f3f000062000000000000620005, 0x7207430062575e035049000000330300234e00000000000000450025351500, 0x6200630072035300330000000054433400330000000062003400000000630033, 0x6200000000000023550015352500453c0036003400186d560000000000003414, 0x75550065003500532533263403002300720062000000005343003303002300, 0x52000700460016])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_224_5 : (checkPacked V1_224 VJ_224 8 128 255 255 254 0x308010089 0x10001000100010003000806020000 (.mk 0 0 [0x6300530023002700280075731403006200000000420033730300625800483d3a, 0x2a00000000730052006300070054004414007403002318000000000052005400, 0x30043330023524700070067060042460044007e57000f005a00743e, 0x624200547900390007007647004a00524d34060037277a00000000, 0x534330300000000000000003515000544730063005303330054005200481400, 0x3473006353004300423323004400520046063600000000000053004300520042, 0x34004200585e1d4925004500005200424c00004250004a4e00000000000000, 0x620052142300031d000033000000000042000000000033030023520044005314, 0x6001f0000004500250053004305007400000000000044430042003453003300, 0x160075157b1400620000000000000052005500541d001615147a0035330062, 0x407a00000000000000000000003463007353004300520042332500454900441d, 0x1e00055545000000000000000544002303004254005355004800180074140052, 0x5300230317007725070000421d001800160079007c0000000053422300620052, 0x5362424400230314007300630043000000000000000000620052427300631400, 0x34007303002352000700760016007400630053000000000000000034, 0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_224_6 : (checkPacked V1_224 VJ_224 8 128 255 255 254 0x308010009 0x10001000100010001000806020080 (.mk 0 0 [0x7300000000000044333234730072006220008060005b005700520070003f2b30, 0x331f0052005000627b1900757300000000000000006500250015056600741634, 0x433200332334004449004f5f7b190075730f2a000000000033000000343200, 0x74007278570054006700370062000000000000000015057200620074, 0x463400140053000372004f006c00521f00004600527700380076231627000000, 0x7300540043330062005200320000320003000000000000630033430056001544, 0x7c000000000043440054001433030052380080003f7219000000000053004264, 0x1473634300035c00000000000000005374006444001433004373000305005256, 0x550033357473000305006400144446340052060000000000, 0x52000000000000000500730325004500534333004400740054340052207b00, 0x6200070075002573006332007d330000001400757300000000544300440063, 0x5200427020190038260000000000000000005443004434005200060017007672, 0x7200030023006244320034005248000000004400530033004300230373007200, 0x3200330052000000004432003473007200420000000000006400547363005300, 0x3500540056004546003800473200000000000073007200635300441400340043, 0x460037007500357333000000000000530072006200032300520033004a003957, 0x50062006453000323001434420054004400524517153600, 0x17000032700000000000000000253405726454006200523247073300000000, 0x3525001574540034447300636232005300430072005200427000000038003632, 0x63004500470017000532003e4643250015486000000000000000000000554500, 0x5744472633400523200352500154300000000000000004472006200733500, 0x1705000000007400620052004473006343007200000000000000000000005545, 0x360006550035005300645463004400620052004300501f00])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_224_7 : (checkPacked V1_224 VJ_224 8 128 255 255 254 0x300010009 0x1000100010001000100000a020000 (.mk 0 0 [0x4200000032003300130346007d000032660030007e7a00371625050015002610, 0x27076e000f0380083000000000000000006300530052430032003303001300, 0x501f60037b0720000000520000000000524300130044005657005400530067, 0x330013420032007200540063005300627d000000144300130033005370, 0x7d00730000000000000000530043336232006400540063130072650042460073, 0x330032401f00000000000000324400420043131500640025007000727f6d00, 0x170000000000007200523200140053001300424300441500255d007300000034, 0x620000000000003443003342005200324400630045005313006215006b005b00, 0x4200320052006300431303006200550072150000005200000052320064005400, 0x6b005b49001800584800000053330042004300130062005238000000000014, 0x53130062005200000000000073006343001333623200520035005325, 0x7c7a003705000000000000000033130300420032064900686e5d005c006b0018, 0x430042003500151475067b0000000000140052004300330013006200460066, 0x17072d000000000000720062327c7a00360017070d00000000440053005232, 0x3400320033730003530043004500540052004200005238005014000e, 0x52003832000e0000000000720062005232000844004900470054005600530037, 0x54005300564600006247000000000000433300450054004458480037341700, 0x353b000000000000001573006300137200620074001400333500050044430037, 0x1355451500740048440000424900590000440013005300420043005240003f00, 0x3600000074006400530043130073000000330013006242000000000000423300, 0x62005232001400630300000000000000320072740064001427444303552500, 0x300157400140000003400730043003356007600520000000000006434007372, 0x446300537333005200])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_224_8 : (checkPacked V1_224 VJ_224 8 128 255 255 254 0x30c010001 0x10001000100010001000002020008 (.mk 0 0 [0x72790d5f006f00771f0000000000007464005400440062534300520023733f0f, 0x72005218000073006300720000000000000000334200320043051573006300, 0x32006200640052150074237900530077730072000000530062330043, 0x77170000524f0063740d0000327e730000000032540044005300526480300000, 0x3423003300520000000000340043003323720062320052004200004200325700, 0x33006200322f0000000000540053423300620052003200000000000054005343, 0x73007200630052740075001828333d400d080000000000540052427300630053, 0x5600530077747300630000000000000000001564443200340062004200550054, 0x555006400530075005473006300720679000000000000420045003515006200, 0x32550035001600530077007573006300720000000000007400343300420032, 0x730063330032186a007858003600550054005200680600000000000074330062, 0x7200620000000005006274730072005267005400772700000000000000004234, 0x6400344433420032004352657600166600251573006300, 0x650045550053006200777600751573006300720000])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_224_9 : (checkPacked V1_224 VJ_224 8 128 255 255 254 0x800308810001 0x10001000100010001000006020008 (.mk 0 0 [0x5400523500000000003500150300624600542300523f000042403b160a0010, 0x30017003c38004e25004d4500000000000072630043006444530034006274, 0x50000000000000000000000000340063720062730033430052320014005323, 0x3300357400540034447232007500250573005300520042700080, 0x15333200343a00350017050025630053000d730000])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_224_10 : (checkPacked V1_224 VJ_224 8 128 255 255 254 0x308814001 0x10001000100010001800006020008 (.mk 0 0 [0x700057400546355640053005272006232003f0069257300360b, 0x43003300530500446300520000000000343323003200460042003f3a00520000, 0x55004332003545006533005200422574200036070000000000540034, 0x6200630045003473000000000034730043330023003200460042003f005200, 0x54006200560053006f0000000073005362320052674f1f003f3b2300000064, 0x5400730044720300140063006200050034350000000072320073030016, 0x5400140300737200634300330055001500620046005332003a00342500, 0x3254000072006200740052373a58000000740054005300430368000000000000, 0x52006900361619000000000000007472006263006433004400530043030052, 0x630053004333007232000000000000000033030062420032740064730072406c, 0x73005232000000000000530043330052720062327400000000003400527300, 0x3274006400447303007200520000000000740064004300540034005303720062, 0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_224_11 : (checkPacked V1_224 VJ_224 8 128 255 255 254 0x308810001 0x10001000100010001800006024008 (.mk 0 0 [0x563004300440073457500146423005400552658002846003600528072, 0x63574004434001400640033235646003800523f000000003300000000, 0x34430033004500534800520008002707006646230b00380028760000000000, 0x556004674005200140026230003000638000052000000000000000000541473, 0x32573003343006454142300345600445c000000000000000033340053003525, 0x3440073635320005400524c00000000000000000000350500740015006300, 0x4674390000000000000564140033005300036500557300000000000064003323, 0x640014440034005473005363230003000800670006070066005256, 0x50014001545640046003335560055236f0068665800080052280000000000, 0x43150025000563740014030073642300000000000000000000735343006303, 0x74530033030014007300440034230000000000000000000035005333, 0x540044731400634325740005005300330045003423004a0b3b00524600, 0x54003400730374000500534300000000007400346300647300534300000000, 0x3f3b0b00272300037a7e007573000000000000000000000045251500644463, 0x6500455500000000000000140053001667005655003500200000520e00003234, 0x63005255000000000000000000007454003414626300533200330003004223, 0x6242005300433300520032000000640044])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_224_12 : (checkPacked V1_224 VJ_224 8 128 255 255 254 0x308010241 0x10001000100010001000006820008 (.mk 0 0 [0x3300532303007325001500541660004000347b0027667400527226, 0x3003200350074003723001f3b006a002700625a007d00777a00000000000300, 0x2315193a00000000000054004400343342003200620052740053031f00000000, 0x63004300035300620052751e2300000000006453005400340062003273, 0x6200631400530032730000000032001400530062740063005257003400270036, 0x3400520036005400620032570075730000000000003300425200540044003400, 0x3323193a000052000000006342004353003300620052000000005300423300, 0x5444534300340052004200321d23000000000043640034004200320058760074, 0x3423003300527773000000520300000000000300523255007700630000000000, 0x64532300334400340054004300527c00000000006400144453005400, 0x32630052006667007d7400])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_224_13 : (checkPacked V1_224 VJ_224 8 128 255 255 254 0x308010201 0x10001000100010001000006820048 (.mk 0 0 [0x5254000000000000000045143500054400340063430033005325001503647223, 0x600260074006a0039004666005256007e00767a000000003325001500050300, 0x6400440034006358006700370057770000430033005300030052000000000053, 0x620052060026650063797b005a007e7a57000032000000006203003300150032, 0x6300520066467626000000000000000000007403006400440014344332003373, 0x6500455500000000630043030062520000000000000000733300034200320062, 0x7463520064440034140032330036004246006226000300560016050025, 0x740034145300660036650362007300053500557a58000000000000000000, 0x5004400730362005232330042150034370000003332000000000000, 0x72100300000000004500530052420044003400350005031500320025000000, 0x5500523a008000757b05190000330072170600000000327300630053004233, 0x4200430062003200720052000000000000440034530043003372006232140073, 0x530043720042006400620052750074003f003e00353b000000004414005300, 0x34005200760035337900720000000000000000554533005400144400340073, 0x5173a00000000000000004473004300630042540074150062003200397a, 0x43006433003452004200325573005300454600620056007200740054006705, 0x530052000000730062750074005500520036007200191d003e000000000000, 0x14440043720073006200523200760053000000420032005500150043450074, 0x720073630064005400620052007800173b0035083300000000007400640054, 0x52007400350005720014326300530064005400620078007e003d73000000, 0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_224_14 : (checkPacked V1_224 VJ_224 8 128 255 255 254 0x308010001 0x10001000100010001000006820208 (.mk 0 0 [0x520032000052463b7a14061d0000000032005400630053005274006273170520, 0x54004400730063430053720062005232000000440042540034006200, 0x5f14000032350000324b0000325b005200000073006353006200523f3a000000, 0x420053550064003400430062000000720062007432005400530067000700344f, 0x4200681400747d000000730053000043003300000000000000001573746333, 0x32006300666700535700777468000000000000330052730072007c7900380075, 0x6600260042066500007300635c0000000063720062327d7a0078580000000000, 0x3300620052730063140000000000143264000000000000336232005300727300, 0x64004454003400534300])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_224_15 : (checkPacked V1_224 VJ_224 8 128 255 255 254 0x300010001 0x1000100010001000100000a020008 (.mk 0 0 [0x52630053230013006256003d000032460010003e3a00771625050015000630, 0x137a234028100000000000000033230013000000000014007200730043320033, 0x6400630053435242003473140033004f002f5d4d000d00371700, 0x623f5d003d0033000074004400730072007000601f233b502720000000000000, 0x7400640044005800180017550000000000001300326300641500050072006000, 0x7363320053004300423d00701f233b00005200000000006300531300726500, 0x74420044006200630043130032360033000000000000544400621300140072, 0x6200000000001372006232007400540073006715000500330000000000007353, 0x443235004200531300524d007215000000620000000063005300134200324300, 0x6200520042780000320000000000000054003414006200630033230025000500, 0x484e5d005c004b00680018580000000054004400340063320033430013005300, 0x5b004b6900180000000000000000007232003323130062004245004369004900, 0x530072234313005200420000000072320052004200755500530500, 0x520042330073006300550054001300623600463c3a00772500, 0x7600172d0000000000540034005272320063005300620075004500151435263b, 0x3278007014002e00170d000000000000007463640054007200620052323c3a00, 0x3600540042005600530077000000000072640055453200540034006200520000, 0x34007300630033005500620052450046254d0040003d17002e000000433400, 0x1473003300747b00775700560000730072670000000000000000056453005432, 0x2355050076000000141300720053000000000000003200346300135200720062, 0x3600520000000034003332001400432300000000000000420032340014076463, 0x5200234600361600257400150500140000006400340073006300335600, 0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_224_16 : (checkPacked V1_224 VJ_224 8 128 255 255 254 0x900010101 0x10001000100010001000200000000 (.mk 0 0 [0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_224_17 : (checkPacked V1_224 VJ_224 8 128 255 255 254 0x101010101 0x10001000100010001000a00000000 (.mk 0 0 [0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_224_18 : (checkPacked V1_224 VJ_224 8 128 255 255 254 0x10100010101 0x10001000100010001000a01000000 (.mk 0 0 [0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_224_19 : (checkPacked V1_224 VJ_224 8 128 255 255 254 0x104010101 0x10001000100010001010a01000000 (.mk 0 0 [0x4542050054730063723400530035330016004426007e393207001015, 0x420000000000000000544200440062333473725500630035005300000000, 0x7500636242006555440025350045004300335700370053170016007734723200, 0x3600640073])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_224_20 : (checkPacked V1_224 VJ_224 8 128 255 255 254 0x108010101 0x10001000100010001010a05000000 (.mk 0 0 [0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_224_21 : (checkPacked V1_224 VJ_224 8 128 255 255 254 0x24100010101 0x10001000100010001010a0d000000 (.mk 0 0 [0x65004345150005350055445258000032686d007d2d002f08042b, 0x723c00167a0028005530005c005a007700000000004443000300427300726520, 0x434200447232000e007928001800177700000042320000000000330003003200, 0x740064005403006372328000000042320e0000000000000000730053330034, 0x680e5800000033005200340062324800000043420044003700000000000005, 0x620042320000000000003203670076006d0025340000323e137a002f00696b, 0x1342001600630300476b005b004b005a006800054300280055006d2d000000, 0x35250003000543420044001532340036004039000000000000003362, 0x73631300030005445242004500530047433c0000423d002f0040000042000000, 0x3200770037003500000000000300054315340074000000000000000000150033, 0x620065005400550052004800000000000000640054624200655572])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_224_22 : (checkPacked V1_224 VJ_224 8 128 255 255 254 0x20100010101 0x10001000100010001014a0d000000 (.mk 0 0 [0x43004232460038007400361539000032540000321f307a0068086d007d042d2b, 0x6400660047160500000000000053000343000000000000000000443433001303, 0x550003007c007900637a00546700640000000000003500150054324400424500, 0x543904107b130300000000000000000000004200756500533273624445004700, 0x562005400634300523200420000000052320066000600054900730064004700, 0x7472426232006e00800000004300523200420045003600530035050000000000, 0x6400544544004333003400360053001606650035006315, 0x5d000000000054003300526200050004320064340063005348180d3900000000, 0x5200423200000000000000340433003242004353006300620052000600540005, 0x4730033623200724200530043005200660063160035000000000072006200, 0x6448390000000000004342004434005332330005000400000000000000004434, 0x336242323e580000326400000063330032540000000062005235006300053200, 0x53003332006243420044003600050000000044334200435500000000006300, 0x54006343005232004200000000000000634333003252004200666a4900000000, 0x6a007d7400006300530033006200527e100077000000000073000500646200, 0x5700640063003e0e000000000000000053004333006300640054001372423262, 0x530033236200520043320042466a003a0059004737006600, 0x530000000000005200423262007263005300430065005c15006400547f7a7b, 0x4300527200623200421500560054005300000062006300750400740054, 0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_224_23 : (checkPacked V1_224 VJ_224 8 128 255 255 254 0x100010101 0x10001000100010001030a0d000000 (.mk 0 0 [0x5f005c005b00571a13000000330062324500004300620052004235007f2f1205, 0x5242004300620000326b000042757b0000000000420043343200330015006f, 0x13005200540025005344004215323f0000321e001d00757b0000320000000063, 0x4200430000000044006300530043130062005242000000000000730043620063, 0x713000000004400534200430035320000000000000034006362005333130032, 0x740063660026001600560053007706657b7a0000420004006300530033752e12, 0x4243004454007300636267150053040074000000000000337242007300, 0x430600350053150075007e007d7c0000140063005300004200520000000000, 0x2757005400530047003672320000000000000072320052003600170046001642, 0x53000043005200427f72100f7b140000000000000000750045340033350037, 0x63006200000000000000456462005444000442004300560063152e0000334755, 0x54340063003352005343004232620000000000004443520042005433003400, 0x4473420043320033007262006b005b0047003639003500630053000000000000, 0x34003372423256006600631600530035000000000000000000540034, 0x533275453400044462005242004300351215746f007f000000, 0x5d00000000040063433300520042803400560000427d002e127c740000000000, 0x62000000000000000004420043003353005400730063006200527232750e, 0x3200747700580075003515330007001600000042000000005300430052420032, 0x34005342004362007204])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_224_24 : (checkPacked V1_224 VJ_224 8 128 255 255 254 0x901010001 0x10001000100010001000200000100 (.mk 0 0 [0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_224_25 : (checkPacked V1_224 VJ_224 8 128 255 255 254 0x10101010001 0x10001000100010001000a00000100 (.mk 0 0 [0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_224_26 : (checkPacked V1_224 VJ_224 8 128 255 255 254 0x101010401 0x10001000100010001010a00000100 (.mk 0 0 [0x6300337252006200420015360053004600434f003e007c3c003f3217002005, 0x5300677232000000000054004400635200530043624200006200720000000000, 0x65640054624200630043004574007325003500775700, 0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_224_27 : (checkPacked V1_224 VJ_224 8 128 255 255 254 0x101010801 0x10001000100010001010a00000500 (.mk 0 0 [0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_224_28 : (checkPacked V1_224 VJ_224 8 128 255 255 254 0x24101010001 0x10001000100010001010a00000d00 (.mk 0 0 [0x331300323448000000000000547200624400730013430052423808142b, 0x250000000000004300333200130372006200003280006b07001757307a1e00, 0x6444720062340042003600534332335d007d2d00003200003200000000037245, 0x1342006272777e00000000000000000000000000357363130003050015, 0x434200323a000062050000621600353e06000032000000000600664500550700, 0x7d2d002f00000000000042150005321c7b000700001300000033003213000000, 0x670054000000004500644342004428000000006300624200433200136d00, 0x3200000000000000004453006300033332003442004300480038280054720077, 0x66555444243003600730054005303003335740064720062007534, 0x73006353233200433400330042003600550054005200380000000000000000, 0x4414720062])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_224_29 : (checkPacked V1_224 VJ_224 8 128 255 255 254 0x20101010001 0x10001000100010001014a00000d00 (.mk 0 0 [0x770000000000004300330003130062420032350056005400370615007d142d2b, 0x4362420044007300060053333200344500380047000335006413000032547a00, 0x361600064535006434003344005300430037320000000000000000, 0x6200150005005400520042003400334300443214207b03130000000000, 0x81d00000000440073005342004300000000003300422549004c4800363c3200, 0x6b0073000000003400530033007252324800185d005400000053004300524238, 0x72320000000072006232000000000000001400720062420043320033056d00, 0x3700000000004342004400723400153200140000000052430033004200450053, 0x626353250005003400430052003242490054004400004300520042, 0x640073005534003600800054720062001d6d5d007d7b32200077000000330052, 0x4e1e000042000000630033430053005200420000000000000000035200427400, 0x34621400635323420044005200380043003300003200335700, 0x2300420032521400530043003506005400725d006c005c057f7a7b, 0x72006200520032420045230063005365002500641400745500750000, 0x443400532332004200433300620052723b0037000000])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_224_30 : (checkPacked V1_224 VJ_224 8 128 255 255 254 0x101010001 0x10001000100010001030a00000d00 (.mk 0 0 [0x3f00353b00000000001404430042520063006236550300003245007f2f0215, 0x320033005242000000000000000052650075250005006343004232000a004737, 0x320e000d00757b000032000000000000000000267574005464000400053443, 0x4434360000003200420500436300000000003442004362007200523200335300, 0x43030000520000000034433200333b00560045460000000000037200624200, 0x54003808201f7b04070300000044005342004300350000000000330032004442, 0x3305007300557200000000003414006300330045005200367200620053324800, 0x5b00000000000000340033050063745500537200623200000000005300433200, 0x45550054006300533200000000000062344200430057003632003360006b00, 0x340052720062005444005343320033004200470036066e000d00000000340033, 0x7555006500530500737d025f74007f0000005200423200000000000000, 0x140073006200527268640000326f0000000000340053420043320033725600, 0x14006300533200334300427200520075650000000033004232, 0x4500630053430042550017006606007d000000000075006300535500657232, 0x43750037272e0200000054140073006300530000020000000000620052320033, 0x32147200620074440063420043006555005305005e7a00000000320400534200, 0x6050075007e007d7c00000000040053420043000000000000000000335200, 0x53007e003e007d7c003c007872320000000000326300540053004700640066, 0x657c7a003800170507000600000000000000750064006365005500545d005a, 0x346200633342320014730072550054005848])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_224_31 : (checkPacked V1_224 VJ_224 8 128 255 255 254 0x20100010201 0x10001000100010001000201000100 (.mk 0 0 [0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_224_32 : (checkPacked V1_224 VJ_224 8 128 255 255 254 0x20102010001 0x10001000100010001000201000300 (.mk 0 0 [0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_224_33 : (checkPacked V1_224 VJ_224 8 128 255 255 254 0x20100010801 0x10001000100010001000203000300 (.mk 0 0 [0x1f553b00353900004400530043005200427700670f0e000d1300082723001c14, 0x4120000000000000000000000005200423200150005005434004345003f1200, 0x50073724264004455320054620063007f3c0074005300757b0038080077, 0x532e3c00000062320042540d0000006200523200420f7a0000000000000000, 0x7400432500530000320062006300000000326300430028003300645e005a0048, 0x53004300427232006200520000620052000000003400730033003252007200, 0x64440043624215350055087457006e000e005300677e3c2e000000, 0xd003e00000000000000430045350054005313726400550052086e0000000000, 0x330062006700462d130000000000001372006200423200521500540075650055, 0x43337242623200000032570054007700000000004232005264004300446300, 0x42326400530043137300720052620063005e0075000000000000000000631573, 0x3300620067573600530056005400470026163c183b13000000000000004400, 0x3300324200440053004300670000000000000000003242002500150574006463, 0x5005355070006004345003500000000000000255200647300626300543400, 0x4200630053723200750068003800000000000000000000447200736300334232, 0x736300337252004400420026160046005300434f003e007c3c32000000005200, 0x63520053004342000000006352005300430042720000000000000000543400, 0x66650075001873007d0048005400382b08000000000000005500540044644562, 0x7500747b00770054004700000000000000006300530033430052004232284600, 0x6200324717000000003432254800380000000000530043005200423262006300, 0x25730500153268002700640000000000002500150500640034730053633300, 0x430042330062003200162b003b0055003d390d00000062320042000000000042, 0x3500150543420044333200346300685700770000000000, 0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_224_34 : (checkPacked V1_224 VJ_224 8 128 255 255 254 0x20100010001 0x10001000100010001000203000b00 (.mk 0 0 [0x6a0000000000050074620064330072025a282d0077341b1f1e001d0300182723, 0x55004373006300530033726200523245000000000044330072004262005202, 0x5202003200355500531700160007360000023b4400000000000065, 0x4400630000000000000045005325000562006300324400353300520042020000, 0x420034140053003715330032003f0052004800353b0000000072005200024200, 0x74005355007f00757b18007714020000000000000000000000447200620073, 0x7a00000000000000000000006400344400436300547200620073320033420565, 0x536600641e3b7900003300420032541d0000000044320053620043005200421f, 0x6252322548006800640000000000000000006362005242330032001606003500, 0x34006300330032530043620042060072670055008000000000000033, 0x530043005200421d2e39003632000032000000320034620054005300520000, 0x62543400440043005200422d030000440043005200427e00007200620073, 0x533005300434500540055730063720062184c007700440000, 0x5846005400520803000000004400340063430033005200420006005372006200, 0x530052004f005c005b003f3300000000000042350063004305001500330048, 0x43030000730072005200000000000000353400250005154200447300630072, 0x331f0d007e393200000042250044000000000000533300420044005206002515, 0x6573006372000000000000000000344205730063006272450054004400530035, 0x5572450054004400533300000000000000050054004434005300434245007600, 0x600540000326d00750008730063007d00482b331800000000000000000642, 0x553435004515000500645243720062320007440042460056, 0x32470054000043007200520042370700000042004300350054005300000000, 0x2515000532000000000052422515000538000000625300630072000500340052, 0x351500053433480000000000007300635200544344423800000000, 0x351500250005320034440042463a33])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_224_35 : (checkPacked V1_224 VJ_224 8 128 255 255 254 0x104010801 0x10001000100010001020201000100 (.mk 0 0 [0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_224_36 : (checkPacked V1_224 VJ_224 8 128 255 255 254 0x108010801 0x10001000100010001020205000100 (.mk 0 0 [0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_224_37 : (checkPacked V1_224 VJ_224 8 128 255 255 254 0x100011801 0x1000100010001000102020d000100 (.mk 0 0 [0x53004300720062005200423200000064005462006300530077131f0020003d12, 0x32420054004400431300730052006669006800350000000063])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_224_38 : (checkPacked V1_224 VJ_224 8 128 255 255 254 0x100450801 0x1000100010001000102020d001100 (.mk 0 0 [0x3b005f003d0039003700463a00004300330052003225002f0007264f003f0f12, 0x3500547464724262323300000042000000000000004232005636001645340043, 0x326a006f6d56000000000000000000000534240014004600060036001600, 0x6d00070000326714000000000000007353003200630072654800670007470043, 0x24723200730052422500430035006445005300150563006f006a, 0x54006700370007270000000035004315002505005300423d34000000520000, 0x43400000000000000000440063004315002505007473003262007236570053, 0x6453005400442472426232070000004232164760000000150500240053, 0x437200492900390000000000000000736253004232351500440000000000, 0x542463520053004300620042550044007576740020000605007f73, 0x570000730033677a007679000000736200630032005300520000000032000000, 0x33006200520000000000006273003342003500150556000000736300330056, 0x7432000053004300330052004200000000005400244200440065050053004363, 0x634200430033007200523500460006007565360055340053003e0067, 0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_224_39 : (checkPacked V1_224 VJ_224 8 128 255 255 254 0x100050801 0x1000100010001000102020d401100 (.mk 0 0 [0x120000000000000000006400737242320012005605620063005300752524100e, 0x553400240046000525060066450054746472426232333b, 0x63004700530043000000000063620052320042730053004300723e2520000000, 0x53006725000000006200630053005200470046002625001534161a0000006200, 0x45004300373a0700750053150000000000740044347232007300650056005400, 0x7700400035000000000000000000000000744472007324320034646200520063, 0x7200160006150000000000005400144434730053004300520042326707000042, 0x25004a284e0020005c5f004c0043000000000000003414730043003262006300, 0x62000000000000000000006462006300453544005400344200522400533a, 0x73250035004434624200630043004707005400530039007600677232000042, 0x260077570054000000540052005312670080791a000000000000000000004574, 0x6200630043151200350025057300330f005f0000000064620072120074, 0x5500530035050000120000120000000000000044346242006300437232000000, 0x6352004300330062320042])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_224_40 : (checkPacked V1_224 VJ_224 8 128 255 255 254 0x100010801 0x1000100010001000102020d041100 (.mk 0 0 [0x240063620055330038002700751573170016002505])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_224_41 : (checkPacked V1_224 VJ_224 8 128 255 255 254 0x108010401 0x10001000100010001020201000900 (.mk 0 0 [0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_224_42 : (checkPacked V1_224 VJ_224 8 128 255 255 254 0x118010001 0x10001000100010001020201000d00 (.mk 0 0 [0x3200347473003800000000007200623200347374006300530075033a0f001002, 0x7403007339003800000000000000004400240063430033005372006200520042, 0x530043004262005200640054006332003300550036])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_224_43 : (checkPacked V1_224 VJ_224 8 128 255 255 254 0x108010045 0x10001000100010001020211000d00 (.mk 0 0 [0x250053420035003c004f00063300402632470000000056460006443728041f02, 0x350005421500270006330040320000000000000000340015450054, 0x72006254000042006244000000004500057300630074005400440053423800, 0x422e00000000000000050024004300720062421500745346730052377d000043, 0x32000000000000250005150006423200244700530035331e000033005200, 0x7900172700000000007464003400243200523300420000004233005300350043, 0x635200426200723200160054336500530075002515003400430a007700363a, 0x320052720064006326005f0054006c3d003c00340000000000000000007473, 0x72006274000500342442330039324f00000000000000620042, 0x4237676447000000004233326f000000000025150035003433003932575f, 0x3400533200353b00100044000000000000004433003400533245740054724e, 0x24620052730063007a00253200004200000000000000542400737200624233, 0x2400737200530062420063005232001500440000000000000035340053003342, 0x44003706087a0076790000320033000000343200000000000000000006755574, 0x34002433720062007300633200420036000556004300520046005400, 0x5300430052170037000000000000530043004232050074002515005272000000, 0x44002434003300530043005200423200000000330032420044006200, 0x54620005006555004342004534003335720073006357005317001600377432, 0x3675])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_224_44 : (checkPacked V1_224 VJ_224 8 128 255 255 254 0x108010005 0x10001000100010001020211000d40 (.mk 0 0 [0x7464620054004434005300330002320035457200730063005500762524201e, 0x675550015450432002400437472007300536e00371702000000000000000000, 0x40033320024006342740062720073153a0006001f2847000000000000000000, 0x33007232003400630043382800160500770075000000000000000000, 0x54447300636200720042005600530047003400523733320a007e790038250000, 0x537300630080006e003e723200000000005200423200000000000000006400, 0x370036060080790a000000000000000062004434003335420045006400430025, 0x4462420052020053007500251500543432730063331f00, 0x640062004402530074005472007300670000327600750000000033723200, 0x335200320054040043004246003700660053007505000002000000, 0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_224_45 : (checkPacked V1_224 VJ_224 8 128 255 255 254 0x108010001 0x10001000100010001020211000d04 (.mk 0 0 [0x2432003300550038002700750573070006002515])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_224_46 : (checkPacked V1_224 VJ_224 8 128 255 255 254 0x80100090009 0x10001000100010001020209000900 (.mk 0 0 [0x4432730003630054005333003443006200520048120218007d2d3008, 0x2e0000000000000043007200520012320200424626003e0036390000000000, 0x3200000000123433005200324700540000004400530072001243005200423707, 0x52003212022600464200445600767a0078005428003700000000421200343300, 0x420038005300752d0000000000000000000000003473530063004333001300, 0x4400540000000000005205001500540044130072430042023700000043005232, 0x341233005200320200000000003212003502000533003443000032, 0x420002320043130033004649006400480000007200620042321f007d00372d, 0x6232000242004303003e0e7a0054006300470064007679330034061700000000, 0x4400530043006200524200343300320700000000000000000000530072, 0x630062520042320002000500644333004400530037007300342e00, 0x4300624200440064000200543200470035335f005c005b006f2f3d00, 0x120065006400447b6600767a3900780054003828000000024200440053000000, 0x42])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_224_47 : (checkPacked V1_224 VJ_224 8 128 255 255 254 0xc0100010009 0x10001000100010001020209080900 (.mk 0 0 [0x420200626f000000000000123202003300450073001555005434005307007f17, 0x7400643300623234180000000000460063440342004327000000430072005200, 0x54005343001242022f004700723703000000000000000065250015, 0x4c0072003f3c0000025747000000000012000242004300164406000000420257, 0x3c00000200000000000054005300333202001200152834000000003212022f00, 0x443440004c2718002d0000000000000534020025123338000002600000023f, 0x4200000000000000000000006500330072020012006232001525004535006443, 0x3808000000000000000000000027260016635200620200750655003212003444, 0x53330032440052420043003512007e7c00000032001200433300480054005200, 0x6242450064740033007200350500657300630053320000000000007362006300, 0x340063005342004300333200000000000000000043])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_224_48 : (checkPacked V1_224 VJ_224 8 128 255 255 254 0x80102410089 0x10001000100010001060209080900 (.mk 0 0 [0x1213003335250005000000121300623f005f4800445700074a34005200423206, 0x45003525000500545303246200433300000000000000000362, 0x373a0000430000000000350012001500130026000700055503002d48004400, 0x24006372006200421303003312004500524a0000000012420328003d, 0x50054340012330300262400130000003400524200132f4b00450044430000, 0x555450000000000005443440042004724030052400000000000000000005215, 0x43030013006200520000120000000012004218030013000012261557006700, 0x5800537a0007737c240300000000000000342400730063004303001342120000, 0x6600636500537b000000000043005200123200337500555600440072004200, 0x5400520078007700636b00000000000043620042001234007200330045005256, 0x7400000000000000003332003500434500552500150005007279004858004700, 0x120043624534005200420036320027003533001800252678, 0x5462433300720042320034770027006700440050005200004238002818, 0x530042620052550064280077000000005300525500772800000000, 0x122543340015740064330029003848000000004300624200321200335805000e, 0x5545740063005300430052420025006215006433120000000000000000522600, 0x15000544344300420036390027004800540052003833000000000000000000, 0x62124500656346005600540053570069006700647c0027730000000000000045, 0x420043007200])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_224_49 : (checkPacked V1_224 VJ_224 8 128 255 255 254 0x8010201008d 0x10001000100010001060209480900 (.mk 0 0 [0x120013003200554500530035283942000012480000125c58004e470054004434, 0x36004535000032000000120000000000000000000000652425000515626333, 0x3738570054440000000000000000006400337300630072006200125225433256, 0x43005200120042060026240013250005001633553b39150035000012, 0x1500734600001255005c003600000000120036002526160006000000000000, 0x3500742425006200050064007333005200464238475400000000124200430025, 0x12000000000000560026005206730016007212640063005300130000000000, 0x1300720042320052067b20781e00182800000013120032003600720075004500, 0x433300423200363929005206007212000000000000433300621200, 0x4313007200423200333c00480038000000000013423212555800000000, 0x4500740025050053004300063312524215240013003500643800001200, 0x5240072120032330000000000000033623205240053001343000000000000, 0x13003343460036005200423a00000043130052004272003e3c32000000000035, 0x6252001200530033004543004200000052120043004200000000000015120005, 0x6212330052250000522f26000062370000001233464a420000000013007200, 0x1312370000534700001200330000520000330052000000000053004313, 0x62000000001213000500646300430035003f33000000150005430013001256, 0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_224_50 : (checkPacked V1_224 VJ_224 8 128 255 255 254 0x80102010089 0x10001000100010001060209480904 (.mk 0 0 [0x4300340063334200440052002432003b003835260080007e0027731b29, 0x4800380055580020002800547e007f7c000000004200330032120037000000, 0x7b00527d16120000120000000000000000000574420044320024003464631268, 0x5556007600240062005200000000000043004205730063007574006600626f00, 0x5f00620078241e00000000000000250015000553006400334443004232003400, 0x38000000000000000032640072730013634300540044006700530052006b6f, 0x4300331332000000000073006300135300433342360055004800540052, 0x430042003600540052320000000000730053330013430052004200361500, 0x121f0000327d0000000000004300330062121300720052004232003400247300, 0x340062003224002500444300330052004200360063005373001505006c007e7c, 0x5300000000000063004333006252003255006500646d0042005a005300000000, 0x54007300000000420043330052320000000000630043330062004200325200, 0x6400443300346300534300620042003252])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_224_51 : (checkPacked V1_224 VJ_224 8 128 255 255 254 0x80100010089 0x1000100010001000106020b080900 (.mk 0 0 [0x334200320046060072005300430035050080007c600000330052003250077920, 0x746300640044520042432400343300320000000000003400240062, 0x62003200654500003276008000706000000000345300430052330032500000, 0x2800547e00787c000000000042340035001533003200000000002442004333, 0x32640058007d7980240000000000003432001500444205330048002d0038, 0x3800003200330034006400540062005200000000050042340032330062005200, 0x53472003200634443006200420633007f002d800000325500003248000042, 0x56b000e00780035330600000000000074620064343342004300000000000000, 0x32001500530062])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_224_52 : (checkPacked V1_224 VJ_224 8 128 255 255 254 0x80100010009 0x10001000100010001060209080980 (.mk 0 0 [0x6303521200320053330000325042004d00585d0000126d00781d001f241b171a, 0x78340000003300050072760074000000750045730074000000000000007300, 0x455442004455050075004800270015730072790052186800777400640076000f, 0x5400300007005260007d7b0075797c00200000000000000000000000006500, 0x75790300000300520000000000000000430042320033130300730072005e0039, 0x730052007800162642000000000042004333006212003245005500155700371b, 0x7232003300550052000000000000000000050074002400623200336612002556, 0x4a420043005e00000000003255665600537a007d7c13000000001242004300, 0x42007300720034005300333200000000003212003700390053006e004c00494e, 0x4247060037000000000073534200430063007233006200521600000000435200, 0x7800000000000000157412007263006453005400053300520032004824260057, 0x33120032721d000032300000003200000000000062320033055873005200, 0x335200420000000000740064730063430062001252004200327a000032782400, 0x15000042000000330042003200000000000000002512001574630064433200, 0x12000000000000340024533200331300524200487e0080006e1e003805, 0x33006200321255001500744200440052005700460600656600767a007e7c1300, 0x43006234120072420044320033005705005200000000000000000034730053, 0x52120063005365004500725573001800000000000000000074546300530064, 0x656e007d006c006200527c0078003873000000000000000032003474420062, 0x7e007579200000000000000000003400630043003233640054420044003705, 0x3270007e007d7c00000000000005007300530074333478007200520070003f, 0x255400443405635342004333006200520073007200000032427900, 0x3500250005726400324443004234153356006200760046160054005200000000, 0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_224_53 : (checkPacked V1_224 VJ_224 8 128 255 255 254 0x100018009 0x100010001000100010a0209000900 (.mk 0 0 [0x3300520042340024631200730053030072660000550054760075152600370016, 0x32355300540043005245421200440024740000000000000000004423004332, 0x38001500540000000042004500527400640076000335005400000000000000, 0x2300520032470042])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_224_54 : (checkPacked V1_224 VJ_224 8 128 255 255 254 0x200100010009 0x100010001000100010a0209008900 (.mk 0 0 [0x647400530e000000000043005200423200070006005d1d007700160015247e, 0xf07000000000000005400725200420062003300447300632432003400570055, 0x350044003400720062004200321254005300330052080063747c006973, 0x1524340043320033000000330072324600360618030000320d790000000000, 0x6400630072005500540052463500000000000000000065634500730072420023, 0x3212430000004300520012423d003e3a000000000000532362320042004300, 0x6263001200233300724232580000003300230072524800000042003212530000, 0x3400460055005200360600000000004200060075451200000000000000150034, 0x380028085d006b005b0077000000000035004300720044007333004200321200, 0x430054240044005200426e0037000000000012005200423200350018005400, 0x3200431200000032])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_224_55 : (checkPacked V1_224 VJ_224 8 128 255 255 254 0x100010029 0x100010001000100012a0209008900 (.mk 0 0 [0x3323005242003200460065006434003500434500550078005400380016200d, 0x5412003200384800720058008073007d7c0700000000000000000056366353, 0x4800000042004500262338082405791d00000000000000000044005333004236, 0x74006400163300530000000000000046746200643423330072001635004d0058, 0x5376003800000000004200127223250043000000332300033500000000120007, 0x5227000e00760000420032000042003248006d000000003323004200325200, 0x5a007700000000000334006242120032004600370000000072430062004233, 0x126b07006400000000000000001266005457007674006400520068080365006a, 0x80016246d00520080005b005747000000352400423700006200520042003200, 0x440042785d0077000000000000000000003463005342120033620032050065, 0x520032501e0708207900000000420032001200000000000052120032246346, 0x342400534200430035120032003305001500636e0080600000003323, 0x3400320000000000003323420012620073003200466500520043003500530000, 0x325b7e05007a007500000000004215005300430072003500540044243300, 0x4200540044005300430000007300630053004300126200520042370000326b, 0x42520054006300720053230033120e00353600321a0075003000370026000000, 0x3555007715000000000043620052004272007300000000003400730043006200, 0x630043230033122400730042003252000e000000000000000062424300524700, 0x3500540005150043003373756a000000532400430042690700000000000034, 0x1232240072003400430033605f00590000000000000024120023530072004232, 0x54004400530000000000003312240073630042003200000000000053230042, 0xe000000000043002332330042340063006200000000003323720032001242, 0x7200324200620005560054005247000000440043230052004237076f0000126b, 0x52004212000000001242003266001600620000000000000000735300633323, 0x12002400520042000000230043])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_224_56 : (checkPacked V1_224 VJ_224 8 128 255 255 254 0x100010009 0x100010001000100012a0209008920 (.mk 0 0 [0x427300630072002455005323463200330045003600751505031f7c, 0x16520500657463005355006266006b005b20000e00180075037f150000000000, 0x1700430016005300350566006b005b0018080075070300000000000000000000, 0x73006700760052007800750053240f0037000000000000004212003255003700, 0x4300520042003400532300337300621200000000420045003634000054007400, 0x3700163e0000000063005300724200430062730e352720000000000000440063, 0x450052730072006342003243005300034758006400780077005400, 0x6300430003004200446200550064005400520800570036007232001800170000, 0x72120032570000000073004300033300343250007700005200420000000000, 0x52000333003408001800720016000000000000340043230042520033030073, 0x3462007300635332004423007200430052004235003300000000003263, 0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_224_57 : (checkPacked V1_224 VJ_224 8 128 255 255 254 0x40100010001 0x10001000100010001020209000908 (.mk 0 0 [0x1300000000000000000044345243320033126500450072550063005317007f07, 0x5460047003700560063005306000000444200000000340063320237006f5f27, 0x33050015744400530200720012420043000000000000320012001574430200, 0x53007543004420003600730040005c7b39080000000000000000000055643432, 0x122f471300000000004300524200443400323300000000000000120033004500, 0x320012003600555600330000000000003200020600530035150005007236, 0x4232730000006400631500067d7c0000006200520002004649004800642d5700, 0x2f00000000000000000000350075740072001600056212000206003644340052, 0x720600363900000000006302000552007200626c005c005b0067000600560027, 0x6376007a0000000000003302120032006600456c006700000000320012625200, 0x6354434730043623200334205120002650045550000000062523200427f00, 0x200344312064d0066000000320002422d000002000000000000000000000000, 0x4212000200053325001532003443004400680045000000000000004233623200, 0x4400530072420043006200023400523300464900481800000000000000005200, 0x150055005300000043005200423200330072005502007e7c0000000000005400, 0x4200433233620000000000000000000035740072446200647300634200433233, 0x440053])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_224_58 : (checkPacked V1_224 VJ_224 8 128 255 255 254 0x180010401 0x10001000100010001060209000908 (.mk 0 0 [0x480d00403b0a0000000000330032427400536300640054006200520f792c29, 0x5600620076005400520000003200000000000042004356150046005245005433, 0x7505260006000062005200020000000000000500530064004544430042003606, 0x7463005600370067000000420024005400440052027600000042023d003e3a00, 0x13723263006200527400340076000000000000000032135500540200240052, 0x23723263006200527400340075790005000000000000006400540073330023, 0x72001615740034007579007800485800540068000600000000000000640054, 0x6343006400440053])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_224_59 : (checkPacked V1_224 VJ_224 8 128 255 255 254 0x210100010401 0x10001000100010001060289000908 (.mk 0 0 [0x160005744300024200453507000600630055005400526e007e0a2c, 0x334200243200430072023e3a00000000430052004232000264006300721f0000, 0x200626600053500524200450053002700480700000000000000004473630062, 0x43520032020063420062004700003248003d57000000000000630064, 0x520042320200000000000054003453006200524202006400634a0044004300, 0x5200423200530043621700770037000600052400727e3c3a0000000000430062, 0x644244333200547300636224005300721e000000000000000063003323, 0x200342400635300430023420032004413004b4a00680048585e000000000000, 0x7505006e23000002000000000000000000000000756545000500736233746400, 0x520200324500540050005a0077003400000000323600460043470044004b00, 0x53330043005242020062003200656900640044181700000000001342, 0x4500645400440063005300430052420034330024006268280032020000320000, 0x3342002313000574005452247300020063003200476400430000000000000000, 0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_224_60 : (checkPacked V1_224 VJ_224 8 128 255 255 254 0x10100810401 0x10001000100010001260289000908 (.mk 0 0 [0x64636a004a00674700626f002d006800552858424d0000004300523200423d0d, 0x320000000000530033231300623200000000000000000000130232002365, 0x33001372002300420032026800000248580000000032002400231302, 0x4200654500440062000000000000004200023213003356000663650000326669, 0x60025000002100000021e4b2400282d48000000000000330200430023130073, 0x7323004342003200656902000002000002000002000000230072640034006200, 0x555333001345003500251574520054003424, 0x2300340076690045005974007300480028380064006e006b00620065557e79, 0x4400730042160025005400520000000000000000006300057224430052003202, 0x2332004400346200435600260065007200520042673b16170000000002, 0x6443004452020074006200230042800000027500390060004700260072570000, 0x65001555006200526900000000004473020063520043006200420000000000, 0x5254004402000002000000000000000053003323420200640034245600760026, 0x66004656000000420000000032420043006515000f0038000800070e00720000, 0x485e1e000e000000000000000000740200330062734200526400540044005363, 0x2600000000000000060564007400232532004500590075020072006800080034, 0x332500350563424300320023240052560034007600656600, 0x337200420032647300250023245300626600060274007656006558006a0000, 0x322400233b007a000602160000002300720200000000000000000000, 0x1e000032620000325200000000735300540063002300620052021f3000100000, 0x2400330023720032004202705f162f3b000000004300420026660065020023, 0x2000000000000000024734300336300530200230042540064660044000000, 0x632300020054734200536900077700431500000244006700000042, 0x540063005333003242004400240000320000])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_224_61 : (checkPacked V1_224 VJ_224 8 128 255 255 254 0x10100010401 0x10001000100010001260289800908 (.mk 0 0 [0x620052420000005200423200475000000032025b004b3400580040003d3b2d, 0x733300520042001302000000000000005300332300440043130032020072, 0x1300320034007200393a0a0044464d080000004300520042323d0d0000, 0x420000000000320013001600060053000736005400373a004442100000025d00, 0x32383a1000000000000000000063230062132500520032027c0078007230, 0x760200750072320023790000020000000000003202130072257c3000000032, 0x5200720062006400542450004000757910020000000000000043004215005206, 0x15050074240034433300230072004200323a060076000000000043330023, 0x2313007200626a00656e1d730000327d30007e007f7c002400000000000000, 0x4300231300720062637000003280000000000000150033320034050074420043, 0x3300250015050072005200000000000000350025004432003300150500744200, 0x3500103b002413000000000000000000000000326200540043630053130600, 0x4362420044340072320025630053006400541d7a000a007705730033007d7c, 0x74])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_224_62 : (checkPacked V1_224 VJ_224 8 128 255 255 254 0x100010401 0x10001000100010001070289000908 (.mk 0 0 [0x55330000323d00003268000000006300534300626400340052004278103a28, 0x75650015726234420043730053630002000600160052003545000832, 0x3453006333004300624200324d0d58007800000000000000000000, 0x3473430053004200027200746366006d005c007b00680055007e790000004232, 0x7d2d002f00000000430052720042321000000000000000000000150005644400, 0x574003400727969004838003202006500])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_224_63 : (checkPacked V1_224 VJ_224 8 128 255 255 254 0x100010021 0x10001000100010001060209000d08 (.mk 0 0 [0x64440073620054340063005300030243005200423f3b137c28, 0x30072020065006200520046240026165f003e00350034003069006c005c2f, 0x18003656000032460052582902007e00000000000000000000006333420032, 0x3050054005374006500527300180000000000007500636500557473, 0x3b00390026290200080000000000330026750063650054580037003600550000, 0x35320034000000000000003300720062004200325500530035006413005216, 0x560000005232000246005a002675791300000000000033420044005362007255, 0x780063087c3b0e29000002000000000053720062000232003400033300430042, 0x26400370000003200330042020072000000003303520042003255007b00, 0x4300720062004216002600000000330003005200324202006200670057004647, 0x25050044005300030033003700260045006400000000000003520002320033, 0x36000000640300630053006200004300520042000000000042000232004324, 0x54000000000000000300527200623200050053554800440042004f1000800037, 0x3600350015330026250005270000320000420000420043006300680e58003700, 0x3262007b00527d7c00780000000000004300520032000242004400373400, 0x4400575f0000000000445300330063430042320054007200348000004300423c, 0x5400346353004300733300620052000000000072330032004677006300, 0x0])).1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
private def raw_224_64 : (checkPacked V1_224 VJ_224 8 128 255 255 254 0x100010001 0x10001000100010001060209000d28 (.mk 0 0 [0x53330013006200034300420000550052006515290025070008003626787c18, 0x33200420043000000523500620064005346001e003700000000000000450573, 0x63004532003335132500154443024600480055000002682858000000000033, 0x253245001e3a0015480000020000000000000000000000267500240062000503, 0x2005300731300033243000000000000000000356400720034331300020343, 0x4333020013423647000000000273030063624a00000000000000630033720062, 0x42004313026600726400000000000000000005030024001500646300530032, 0x6353080000022f006a676c0000001303007215000000000000006353000333, 0x2664006c001500000200000000000000000043003300130032420072020503, 0x430248007a6c0028000000000000003342004400737232000500631300620002, 0x4466024a000000000000000000543200342452007300330072630053130003, 0x480029000e0000000000000000000034633300430353003242007300460072, 0x64006270004500420000007232004200025800000000000200030700361343, 0x62420043001300020048002432003d0d08007d7c0e00000000007200320244, 0x2320003001500440043560062007600523b1360003900000000006300530072, 0x623200630053000343007200420056000000000000000063005300724200, 0x720054003474006200760039001707005260007d7b0075797c001000360000, 0x30042000000000000000025001556])).1 = true := by decide +kernel
private theorem cert_224 : NodeRefuted V1_224 VJ_224 IR_224 IB_224 :=
  (branchNode_ok (R := IR_224) (B := IB_224) (R1 := 0x300010001) (B1 := 0x10001000100010001000200000000) ⟨2, by decide⟩ ⟨1, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x300010001) (B := 0x10001000100010001000000000000) (R1 := 0x300030001) (B1 := 0x10001000100010001000000020000) ⟨1, by decide⟩ ⟨1, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_224_0) (branchNode_ok (R := 0x300010001) (B := 0x10001000100010001000000020000) (R1 := 0x302010001) (B1 := 0x10001000100010001000002020000) ⟨1, by decide⟩ ⟨9, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_224_1) (branchNode_ok (R := 0x300010001) (B := 0x10001000100010001000002020000) (R1 := 0x300010009) (B1 := 0x10001000100010001000002020008) ⟨0, by decide⟩ ⟨3, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x300010009) (B := 0x10001000100010001000002020000) (R1 := 0x308010009) (B1 := 0x1000100010001000100000a020000) ⟨1, by decide⟩ ⟨11, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x308010009) (B := 0x10001000100010001000002020000) (R1 := 0xb08010009) (B1 := 0x10001000100010001000802020000) ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_224_2) (branchNode_ok (R := 0x308010009) (B := 0x10001000100010001000802020000) (R1 := 0x30c010009) (B1 := 0x10001000100010001000806020000) ⟨1, by decide⟩ ⟨10, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_224_3) (branchNode_ok (R := 0x308010009) (B := 0x10001000100010001000806020000) (R1 := 0x308010089) (B1 := 0x10001000100010001000806020080) ⟨0, by decide⟩ ⟨7, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x308010089) (B := 0x10001000100010001000806020000) (R1 := 0x2000308010089) (B1 := 0x10001000100010003000806020000) ⟨3, by decide⟩ ⟨1, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_224_4) (leafNode_ok raw_224_5)) (leafNode_ok raw_224_6)))) (leafNode_ok raw_224_7)) (branchNode_ok (R := 0x300010001) (B := 0x10001000100010001000002020008) (R1 := 0x308010001) (B1 := 0x1000100010001000100000a020008) ⟨1, by decide⟩ ⟨11, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x308010001) (B := 0x10001000100010001000002020008) (R1 := 0x30c010001) (B1 := 0x10001000100010001000006020008) ⟨1, by decide⟩ ⟨10, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_224_8) (branchNode_ok (R := 0x308010001) (B := 0x10001000100010001000006020008) (R1 := 0x308810001) (B1 := 0x10001000100010001000006820008) ⟨1, by decide⟩ ⟨7, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x308810001) (B := 0x10001000100010001000006020008) (R1 := 0x800308810001) (B1 := 0x10001000100010001800006020008) ⟨2, by decide⟩ ⟨15, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_224_9) (branchNode_ok (R := 0x308810001) (B := 0x10001000100010001800006020008) (R1 := 0x308814001) (B1 := 0x10001000100010001800006024008) ⟨0, by decide⟩ ⟨14, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_224_10) (leafNode_ok raw_224_11))) (branchNode_ok (R := 0x308010001) (B := 0x10001000100010001000006820008) (R1 := 0x308010201) (B1 := 0x10001000100010001000006820208) ⟨0, by decide⟩ ⟨9, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x308010201) (B := 0x10001000100010001000006820008) (R1 := 0x308010241) (B1 := 0x10001000100010001000006820048) ⟨0, by decide⟩ ⟨6, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_224_12) (leafNode_ok raw_224_13)) (leafNode_ok raw_224_14)))) (leafNode_ok raw_224_15))))) (branchNode_ok (R := 0x100010001) (B := 0x10001000100010001000200000000) (R1 := 0x100010101) (B1 := 0x10001000100010001000200000100) ⟨0, by decide⟩ ⟨8, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x100010101) (B := 0x10001000100010001000200000000) (R1 := 0x900010101) (B1 := 0x10001000100010001000a00000000) ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_224_16) (branchNode_ok (R := 0x100010101) (B := 0x10001000100010001000a00000000) (R1 := 0x101010101) (B1 := 0x10001000100010001000a01000000) ⟨1, by decide⟩ ⟨8, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_224_17) (branchNode_ok (R := 0x100010101) (B := 0x10001000100010001000a01000000) (R1 := 0x10100010101) (B1 := 0x10001000100010001010a01000000) ⟨2, by decide⟩ ⟨8, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_224_18) (branchNode_ok (R := 0x100010101) (B := 0x10001000100010001010a01000000) (R1 := 0x104010101) (B1 := 0x10001000100010001010a05000000) ⟨1, by decide⟩ ⟨10, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_224_19) (branchNode_ok (R := 0x100010101) (B := 0x10001000100010001010a05000000) (R1 := 0x108010101) (B1 := 0x10001000100010001010a0d000000) ⟨1, by decide⟩ ⟨11, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_224_20) (branchNode_ok (R := 0x100010101) (B := 0x10001000100010001010a0d000000) (R1 := 0x20100010101) (B1 := 0x10001000100010001030a0d000000) ⟨2, by decide⟩ ⟨9, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x20100010101) (B := 0x10001000100010001010a0d000000) (R1 := 0x24100010101) (B1 := 0x10001000100010001014a0d000000) ⟨2, by decide⟩ ⟨6, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_224_21) (leafNode_ok raw_224_22)) (leafNode_ok raw_224_23))))))) (branchNode_ok (R := 0x100010001) (B := 0x10001000100010001000200000100) (R1 := 0x101010001) (B1 := 0x10001000100010001000201000100) ⟨1, by decide⟩ ⟨8, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x101010001) (B := 0x10001000100010001000200000100) (R1 := 0x901010001) (B1 := 0x10001000100010001000a00000100) ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_224_24) (branchNode_ok (R := 0x101010001) (B := 0x10001000100010001000a00000100) (R1 := 0x10101010001) (B1 := 0x10001000100010001010a00000100) ⟨2, by decide⟩ ⟨8, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_224_25) (branchNode_ok (R := 0x101010001) (B := 0x10001000100010001010a00000100) (R1 := 0x101010401) (B1 := 0x10001000100010001010a00000500) ⟨0, by decide⟩ ⟨10, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_224_26) (branchNode_ok (R := 0x101010001) (B := 0x10001000100010001010a00000500) (R1 := 0x101010801) (B1 := 0x10001000100010001010a00000d00) ⟨0, by decide⟩ ⟨11, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_224_27) (branchNode_ok (R := 0x101010001) (B := 0x10001000100010001010a00000d00) (R1 := 0x20101010001) (B1 := 0x10001000100010001030a00000d00) ⟨2, by decide⟩ ⟨9, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x20101010001) (B := 0x10001000100010001010a00000d00) (R1 := 0x24101010001) (B1 := 0x10001000100010001014a00000d00) ⟨2, by decide⟩ ⟨6, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_224_28) (leafNode_ok raw_224_29)) (leafNode_ok raw_224_30)))))) (branchNode_ok (R := 0x100010001) (B := 0x10001000100010001000201000100) (R1 := 0x20100010001) (B1 := 0x10001000100010001020201000100) ⟨2, by decide⟩ ⟨9, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x20100010001) (B := 0x10001000100010001000201000100) (R1 := 0x20100010201) (B1 := 0x10001000100010001000201000300) ⟨0, by decide⟩ ⟨9, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_224_31) (branchNode_ok (R := 0x20100010001) (B := 0x10001000100010001000201000300) (R1 := 0x20102010001) (B1 := 0x10001000100010001000203000300) ⟨1, by decide⟩ ⟨9, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_224_32) (branchNode_ok (R := 0x20100010001) (B := 0x10001000100010001000203000300) (R1 := 0x20100010801) (B1 := 0x10001000100010001000203000b00) ⟨0, by decide⟩ ⟨11, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_224_33) (leafNode_ok raw_224_34)))) (branchNode_ok (R := 0x100010001) (B := 0x10001000100010001020201000100) (R1 := 0x100010801) (B1 := 0x10001000100010001020201000900) ⟨0, by decide⟩ ⟨11, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x100010801) (B := 0x10001000100010001020201000100) (R1 := 0x104010801) (B1 := 0x10001000100010001020205000100) ⟨1, by decide⟩ ⟨10, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_224_35) (branchNode_ok (R := 0x100010801) (B := 0x10001000100010001020205000100) (R1 := 0x108010801) (B1 := 0x1000100010001000102020d000100) ⟨1, by decide⟩ ⟨11, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_224_36) (branchNode_ok (R := 0x100010801) (B := 0x1000100010001000102020d000100) (R1 := 0x100011801) (B1 := 0x1000100010001000102020d001100) ⟨0, by decide⟩ ⟨12, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_224_37) (branchNode_ok (R := 0x100010801) (B := 0x1000100010001000102020d001100) (R1 := 0x100050801) (B1 := 0x1000100010001000102020d041100) ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x100050801) (B := 0x1000100010001000102020d001100) (R1 := 0x100450801) (B1 := 0x1000100010001000102020d401100) ⟨1, by decide⟩ ⟨6, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_224_38) (leafNode_ok raw_224_39)) (leafNode_ok raw_224_40))))) (branchNode_ok (R := 0x100010001) (B := 0x10001000100010001020201000900) (R1 := 0x108010001) (B1 := 0x10001000100010001020209000900) ⟨1, by decide⟩ ⟨11, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x108010001) (B := 0x10001000100010001020201000900) (R1 := 0x108010401) (B1 := 0x10001000100010001020201000d00) ⟨0, by decide⟩ ⟨10, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_224_41) (branchNode_ok (R := 0x108010001) (B := 0x10001000100010001020201000d00) (R1 := 0x118010001) (B1 := 0x10001000100010001020211000d00) ⟨1, by decide⟩ ⟨12, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_224_42) (branchNode_ok (R := 0x108010001) (B := 0x10001000100010001020211000d00) (R1 := 0x108010005) (B1 := 0x10001000100010001020211000d04) ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x108010005) (B := 0x10001000100010001020211000d00) (R1 := 0x108010045) (B1 := 0x10001000100010001020211000d40) ⟨0, by decide⟩ ⟨6, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_224_43) (leafNode_ok raw_224_44)) (leafNode_ok raw_224_45)))) (branchNode_ok (R := 0x100010001) (B := 0x10001000100010001020209000900) (R1 := 0x100010009) (B1 := 0x10001000100010001020209000908) ⟨0, by decide⟩ ⟨3, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x100010009) (B := 0x10001000100010001020209000900) (R1 := 0x80100010009) (B1 := 0x100010001000100010a0209000900) ⟨2, by decide⟩ ⟨11, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x80100010009) (B := 0x10001000100010001020209000900) (R1 := 0x80100090009) (B1 := 0x10001000100010001020209080900) ⟨1, by decide⟩ ⟨3, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_224_46) (branchNode_ok (R := 0x80100010009) (B := 0x10001000100010001020209080900) (R1 := 0xc0100010009) (B1 := 0x10001000100010001060209080900) ⟨2, by decide⟩ ⟨10, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_224_47) (branchNode_ok (R := 0x80100010009) (B := 0x10001000100010001060209080900) (R1 := 0x80100010089) (B1 := 0x10001000100010001060209080980) ⟨0, by decide⟩ ⟨7, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x80100010089) (B := 0x10001000100010001060209080900) (R1 := 0x80102010089) (B1 := 0x1000100010001000106020b080900) ⟨1, by decide⟩ ⟨9, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x80102010089) (B := 0x10001000100010001060209080900) (R1 := 0x80102410089) (B1 := 0x10001000100010001060209480900) ⟨1, by decide⟩ ⟨6, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_224_48) (branchNode_ok (R := 0x80102010089) (B := 0x10001000100010001060209480900) (R1 := 0x8010201008d) (B1 := 0x10001000100010001060209480904) ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_224_49) (leafNode_ok raw_224_50))) (leafNode_ok raw_224_51)) (leafNode_ok raw_224_52)))) (branchNode_ok (R := 0x100010009) (B := 0x100010001000100010a0209000900) (R1 := 0x100018009) (B1 := 0x100010001000100010a0209008900) ⟨0, by decide⟩ ⟨15, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_224_53) (branchNode_ok (R := 0x100010009) (B := 0x100010001000100010a0209008900) (R1 := 0x200100010009) (B1 := 0x100010001000100012a0209008900) ⟨2, by decide⟩ ⟨13, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_224_54) (branchNode_ok (R := 0x100010009) (B := 0x100010001000100012a0209008900) (R1 := 0x100010029) (B1 := 0x100010001000100012a0209008920) ⟨0, by decide⟩ ⟨5, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_224_55) (leafNode_ok raw_224_56))))) (branchNode_ok (R := 0x100010001) (B := 0x10001000100010001020209000908) (R1 := 0x40100010001) (B1 := 0x10001000100010001060209000908) ⟨2, by decide⟩ ⟨10, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_224_57) (branchNode_ok (R := 0x100010001) (B := 0x10001000100010001060209000908) (R1 := 0x100010401) (B1 := 0x10001000100010001060209000d08) ⟨0, by decide⟩ ⟨10, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x100010401) (B := 0x10001000100010001060209000908) (R1 := 0x180010401) (B1 := 0x10001000100010001060289000908) ⟨1, by decide⟩ ⟨15, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_224_58) (branchNode_ok (R := 0x100010401) (B := 0x10001000100010001060289000908) (R1 := 0x10100010401) (B1 := 0x10001000100010001070289000908) ⟨2, by decide⟩ ⟨8, by decide⟩ (by decide +kernel) (by decide +kernel) (branchNode_ok (R := 0x10100010401) (B := 0x10001000100010001060289000908) (R1 := 0x210100010401) (B1 := 0x10001000100010001260289000908) ⟨2, by decide⟩ ⟨13, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_224_59) (branchNode_ok (R := 0x10100010401) (B := 0x10001000100010001260289000908) (R1 := 0x10100810401) (B1 := 0x10001000100010001260289800908) ⟨1, by decide⟩ ⟨7, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_224_60) (leafNode_ok raw_224_61))) (leafNode_ok raw_224_62))) (branchNode_ok (R := 0x100010001) (B := 0x10001000100010001060209000d08) (R1 := 0x100010021) (B1 := 0x10001000100010001060209000d28) ⟨0, by decide⟩ ⟨5, by decide⟩ (by decide +kernel) (by decide +kernel) (leafNode_ok raw_224_63) (leafNode_ok raw_224_64)))))))))))

end R45H1Direct

theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H4_R1_H3_R2.H1 := by
  intro r hmax hcol
  have hmax' : ∀ p q, R45H1Direct.IsAuto 8 R45H1Direct.g8Mask p → R45H1Direct.IsAuto 16 R45H1Direct.g16Mask q →
      R45H1Direct.lexCol R45H1Direct.allCols (R45H1Direct.extRows (fun i j => r (p i) (q j))) ≤
      R45H1Direct.lexCol R45H1Direct.allCols (R45H1Direct.extRows r) := by
    intro p q hp hq
    have hm := hmax p q hp hq
    change OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H4_R1_H3_R2.H1.lex _ _ ≤
           OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H4_R1_H3_R2.H1.lex _ _ at hm
    rwa [R45H1Direct.h1_lex_eq, R45H1Direct.h1_lex_eq] at hm
  have hcol' : R45H1Direct.colWord (fun i => r i 0) ∈ [164, 168, 200, 208, 224] := by
    rwa [R45H1Direct.h1_lex_eq] at hcol
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hcol'
  rcases hcol' with h | h | h | h | h
  · exact R45H1Direct.refute_col R45H1Direct.meta_164 R45H1Direct.cert_164 r hmax' h
  · exact R45H1Direct.refute_col R45H1Direct.meta_168 R45H1Direct.cert_168 r hmax' h
  · exact R45H1Direct.refute_col R45H1Direct.meta_200 R45H1Direct.cert_200 r hmax' h
  · exact R45H1Direct.refute_col R45H1Direct.meta_208 R45H1Direct.cert_208 r hmax' h
  · exact R45H1Direct.refute_col R45H1Direct.meta_224 R45H1Direct.cert_224 r hmax' h
