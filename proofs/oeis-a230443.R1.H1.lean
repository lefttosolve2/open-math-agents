import OMAReductions.R_oeis_a230443_R1

/-! The seven-bit entry at position n selects one of 96 gaps d.
The proposed prime pair is n-d, n+d. Each used prime is tested once against
every possible prime divisor through 53. Each gap is checked with the original
binary-run function; the checks over n are divided into blocks of 32. -/

namespace GoldbachRunsFinite

private def primeBit (n : ℕ) := (0x820000800000200020020000008800820020020008808028000000a08220008008020208200808000220808220008000a20a00200800220200a00828808228820808a00800200220200028008000020a08808020000800000220808008220008208008220a20800208828200000a00220820228000808a00020208800000800020200a20a00028008028a00208020008028020808a20808200000a00028000208200200a28820008000808008020028820000820820200a00200a20000028820000200828228220008808808220800808008008228a00800828808228800200800020208200000000828008a20a08a00008020020a08220020208200808028000020820208228800020a00a00828028220020808208800208220200808800008a20008a20008028a00a00200800220220808820808020200808220028208a00800a20828208020a08200820000a00208808808008a20208828028020220208820808228020800228800200a20a08208028228800800a28028208820a00a08800228a20208828828208a20a08a28ac : ℕ).testBit n
private def smallPrimes : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53]
private def trial (p : ℕ) := smallPrimes.all (fun k => decide (p<k^2 ∨ p%k≠0))
private def gap (i : ℕ) := ((0xe1d833fcf93cce7384cf318c33009f2709021c842047e1ec781dc731c86f1b0671986418c611805f1384811c4410c42104400fc3e0f43c0e8390e0370d8340cc320c4300bc2e0b02809c2609023088210801f0781d0701b06819060170581404c120441003c0e0340c02c0a0240801c060140400c0200400 : ℕ) >>> (10*i)) % 1024
private def packed (b : ℕ) : ℕ :=
  if b<47 then
    if b<23 then
      if b<11 then
        if b<5 then
          if b<2 then
            if b<1 then
              0x4009080c30500241030004003040c001000c10300040010000000
            else
              0x824001003c203181c009100c605003c103000400304240050c0c209
          else
            if b<3 then
              0xc3c209181c0091c0c605003c1090014303083c001000c10f0014303
            else
              if b<4 then
                0x3460f1c24907182450f183400f040c001000c10300040030424007
              else
                0x1024007240c20f000400914803050c3c509000401a080c3050068125
        else
          if b<8 then
            if b<6 then
              0x244090c1431a1424001003c203241c009100c605003c10f0014603
            else
              if b<7 then
                0x2ce891094311243c70f003490f20683072e2451a0004003040c001
              else
                0x1c0cb8b00684092e143201c2400100942030c14009040c001000c11a
          else
            if b<9 then
              0xcdc41a0004003043c0050c0c2090004025080dd0700b4503244c00f
            else
              if b<10 then
                0x1888020040c001000c125006061a1424e87243c70f183400f2868905
              else
                0x40c001008045b0c155091120016240c80f004492d14806073a2451a
      else
        if b<17 then
          if b<14 then
            if b<12 then
              0x3c1370014b83103c018180c50f001c90f090c6070024503241400f
            else
              if b<13 then
                0xc14ecf142400b2e6820f0c4c02004b400d0c3c209241c0091c0c605
              else
                0x1c0c605013c1090014303083c00100245250c1430f3294001009480f
          else
            if b<15 then
              0x10c50f183430f1024e8b0080103000400304240070c80209181c009
            else
              if b<16 then
                0x182c043200c9050094109002c34d083c31c008014300583370894913
              else
                0x28b4011249509a1834b891469f13476c82000040323694e870c68509
        else
          if b<20 then
            if b<18 then
              0x180c20f0004054080dd07003d203182c00f108178554684250058b83
            else
              if b<19 then
                0x1c603083c0010120203241c00f2a0c60b003c40f46146201024030
              else
                0x1094305246870f002c60f1c683072e24a1a00040030468005540c409
          else
            if b<21 then
              0x18944090c1c637143c001003c203461c009100df85003c1030004020
            else
              if b<22 then
                0x3a600094d0d1855480809007065a0880b870024a03541400f046800b
              else
                0x116c030180c548001d50f089461300248322e14ea536240185e80232
    else
      if b<35 then
        if b<29 then
          if b<26 then
            if b<24 then
              0xcc82370c2c009043c0055e0ca09001d509086831100241320015183
            else
              if b<25 then
                0x182c01a32811852480a56006061a1c94e872424a20463400f046801c
              else
                0x1024001000c103000400910243050cdc80f000402d28809070cb4d9a
          else
            if b<27 then
              0x13c103000400304680181868509461c90f1c3c60d003c81a2e14354
            else
              if b<28 then
                0x183518f36b4e9e0080103000400304b403918dc509181c6091564630
              else
                0x283dd05683db09002ced8086831800681480058bd12094913189450f
        else
          if b<32 then
            if b<30 then
              0x189450f463400f3e0df1300dc4032e1403204240110cc822d7e2c009
            else
              if b<31 then
                0x1da2d0881507003c5031878032100d18500b410f006061a4225f87
              else
                0x142400100b42030c14054049400b2e3c41a0c2c9092a3c00d240c825
          else
            if b<33 then
              0xc3d0a5000400f1c3c30568244090060b83083c001002455a0c1430f
            else
              if b<34 then
                0x44ba01d0c60b242470f1834bad2894013460c22000040091494305
              else
                0x150c007753422d241c00f140c60d003c4033a1401a040c001000c151
      else
        if b<41 then
          if b<38 then
            if b<36 then
              0xdcfa52e4519a289460b543c71a2444ea52a800182e0cd9a0070e83
            else
              if b<37 then
                0x3a2c02d103cb8518c8a09004494f083d1bb00245327c1434d32dc001
              else
                0x4dc00b249440f0c60620143c00d253c2208a1c025140da18003cf83
          else
            if b<39 then
              0x3a8070f0cac90914b400d540c22d0004043080c6070024403241400f
            else
              if b<40 then
                0x401a203cba218805093a4518f1c94e960158a1a2e14ba5366800b
              else
                0x102460b003c103000400304240050c0c2090004009080c3050170103
        else
          if b<44 then
            if b<42 then
              0x2e94a206888ecd3e6a09c3ab4fa5008918308940010164532181c309
            else
              if b<43 then
                0x541c02d140dfb500dd38346d40254cb5d3b5e6944f3a59a2d2869791
              else
                0x3280b853a00d9a0060ed91c81d1e2425b436834bb7210c01368b4232
          else
            if b<45 then
              0x24503181402d040c001000c10f00ac6251425187823c7251870054
            else
              if b<46 then
                0x2c90f1c3c3112e2451a0060b830868001000c125001c30f0824607
              else
                0x2824e8b00b47034614025040c001000c103000400911503052e3c725
  else
    if b<70 then
      if b<58 then
        if b<52 then
          if b<49 then
            if b<48 then
              0x2edc525004cea50869798010c5203a6031a2158e930094a8f2e4434d
            else
              0x3430f08249070024703181405904b40052e0c732002c909363c30d
          else
            if b<50 then
              0x43c00d183c7098a1c909283d18d003c11a004c32008dc31c006810f
            else
              if b<51 then
                0x7e8040900ec603083c00100242030c1400f040c00100c82030c14032
              else
                0x1550348940425f3480f7c3552d14dc9162e3ca9a244c01a2a80b85
        else
          if b<55 then
            if b<53 then
              0x46801c9880a51685950f1c3c60d8e3ca3224a51ad58b4001000c132
            else
              if b<54 then
                0xc6884d000401a2b50b870d7ca43182c00f1d591850c944200004003
              else
                0x626032a8001eae0cda50035f83153c0077c3c25118340091550e85
          else
            if b<56 then
              0x3ec8001000c1370016b833f20022a63c725184628928c86169c3cd9a
            else
              if b<57 then
                0x94548687030f3f7578b00b4ac32e1491a295800b194475b0c1e089
              else
                0x2e1e6432868918003caa0a44cea510b519818813c300a4925096d196
      else
        if b<64 then
          if b<61 then
            if b<59 then
              0x1c3e2850cb44090004003040c001000c1510016803203c00d1944520
            else
              if b<60 then
                0x194480f46880252a0dfcb0068c833a700203e251910d4470f682c043
              else
                0x40564c81d303a2440968ad1b266dc00100c8aad6860bb7142680d
          else
            if b<62 then
              0x950e870120c832e580252ac8913468070f3a2c61a37220962f60a2d
            else
              if b<63 then
                0x180c70f001ce890880307002410300040030578005180c509001c620
              else
                0x461c95b329460d00b4ca024143433e80001006875e0c14909112000d
        else
          if b<67 then
            if b<65 then
              0x1425a070cc8509244400f1c0d51800b445c3a14e9a323c0221880a2d
            else
              if b<66 then
                0x68a4f2e1c35b429460b003c70f74143251024001000c103000402d
              else
                0x4003050c0050c0c251000400f1c3c60d98244098a4d19a203c001
          else
            if b<68 then
              0x3e80e9e7c252254635fde58b4013553c2322e6000914dc6050c3c437
            else
              if b<69 then
                0xdc13700adf25490d79192c872d18a552d32c97963a9531a00611b7
              else
                0x400f3f3578b7e2440f2e34637203c0117f3c251461c0093e0ce85
    else
      if b<82 then
        if b<76 then
          if b<73 then
            if b<71 then
              0x40c001003cad12e2d509103d18d183c70f00a63d109443070094103
            else
              if b<72 then
                0xc24420182c00f04c8005240c42d00a4603143c0077c242200c1c048
              else
                0x545802528dc9133a3c70f5e2c61a2b68b962468a2500040253281187
          else
            if b<74 then
              0x143c9073a3c52d184c00f200e48500941090014303082400100b4203
            else
              if b<75 then
                0x1507038e1404804240050c0c21a00040030494005240c8250034643
              else
                0x981c625143d50d00b5203544c04d2a0cb9c0068d893a443201c2660b
        else
          if b<79 then
            if b<77 then
              0x83df8d017454d243430f5c25f0b00c8a83681403704940401935089
            else
              if b<78 then
                0x466942d8a3680f70dc9296920ab7aad405604c8005680d709001dd56
              else
                0x2e15d51290c042693c75e7f191894882b9e928121a0071fd42ab4bb0
          else
            if b<80 then
              0x290c0222e0c2480004009080c305017010900f430f08c9a0b0025b2d
            else
              if b<81 then
                0x134fc83a1c3203295f9c00958a024464c3289550b2e6870f8278932
              else
                0x74e401a049403b0cc825a68d402d1c3c60d5f3c409544dd4d483c001
      else
        if b<88 then
          if b<85 then
            if b<83 then
              0x10803056880d8f003461a42b55072570a1a7e3400f4d0df930c80420
            else
              if b<84 then
                0xc11a0014903103c00d180c50f001da090880307003c1030004037
              else
                0x2cb83083c001000c14f001c30f08246070024503181400f040c001
          else
            if b<86 then
              0x4940130cc82202e2c0091494e850c3ca4800040251c3c3053a24409
            else
              if b<87 then
                0xc3d725182c01a2adcb8524dca4800606201d0ce8724253b74634025
              else
                0x2458bdd1025f8b3b7470f0004003050c0050c0c22d00040431480907
        else
          if b<91 then
            if b<89 then
              0x8c86070025203541405b053401c1868d892e1d19a2944e91003c81a
            else
              if b<90 then
                0x150a207e34e8f482490b3b44737a66001a04940055e0d089001c65a
              else
                0x681c048140d53b003de038a2c059103da051950d8900ecba0093eb96
          else
            if b<92 then
              0x323e38d0164a1a252834f2a69f0b0134d8f9c14920882403018c820f
            else
              if b<93 then
                0x4761448000402d080e48700244038a1404d043c02b190ca89921c91a
              else
                0x10120c9a2e60ed62881f1e2e3c70f744c94f2b50b96

private def choice (n : ℕ) := (packed (n/32) >>> (7*(n%32))) % 128

private def Row (n : ℕ) : Prop :=
  let i := choice n
  let d := gap i
  (primeBit n=true → 2 ≤ n ∧ trial n=true) ∧
  (1 < n → n ≤ 3000 → n ≠ 1402 → i < 96 ∧ d<n ∧ n+d ≤ 3187 ∧
    primeBit (n-d) = true ∧ primeBit (n+d) = true)

private instance (n : ℕ) : Decidable (Row n) := by unfold Row; infer_instance
private def block (b : ℕ) :=
  (List.range 32).all (fun j => decide (3187<b*32+j ∨ Row (b*32+j)))

private theorem block_0 : block 0 = true := by decide +kernel
private theorem block_1 : block 1 = true := by decide +kernel
private theorem block_2 : block 2 = true := by decide +kernel
private theorem block_3 : block 3 = true := by decide +kernel
private theorem block_4 : block 4 = true := by decide +kernel
private theorem block_5 : block 5 = true := by decide +kernel
private theorem block_6 : block 6 = true := by decide +kernel
private theorem block_7 : block 7 = true := by decide +kernel
private theorem block_8 : block 8 = true := by decide +kernel
private theorem block_9 : block 9 = true := by decide +kernel
private theorem block_10 : block 10 = true := by decide +kernel
private theorem block_11 : block 11 = true := by decide +kernel
private theorem block_12 : block 12 = true := by decide +kernel
private theorem block_13 : block 13 = true := by decide +kernel
private theorem block_14 : block 14 = true := by decide +kernel
private theorem block_15 : block 15 = true := by decide +kernel
private theorem block_16 : block 16 = true := by decide +kernel
private theorem block_17 : block 17 = true := by decide +kernel
private theorem block_18 : block 18 = true := by decide +kernel
private theorem block_19 : block 19 = true := by decide +kernel
private theorem block_20 : block 20 = true := by decide +kernel
private theorem block_21 : block 21 = true := by decide +kernel
private theorem block_22 : block 22 = true := by decide +kernel
private theorem block_23 : block 23 = true := by decide +kernel
private theorem block_24 : block 24 = true := by decide +kernel
private theorem block_25 : block 25 = true := by decide +kernel
private theorem block_26 : block 26 = true := by decide +kernel
private theorem block_27 : block 27 = true := by decide +kernel
private theorem block_28 : block 28 = true := by decide +kernel
private theorem block_29 : block 29 = true := by decide +kernel
private theorem block_30 : block 30 = true := by decide +kernel
private theorem block_31 : block 31 = true := by decide +kernel
private theorem block_32 : block 32 = true := by decide +kernel
private theorem block_33 : block 33 = true := by decide +kernel
private theorem block_34 : block 34 = true := by decide +kernel
private theorem block_35 : block 35 = true := by decide +kernel
private theorem block_36 : block 36 = true := by decide +kernel
private theorem block_37 : block 37 = true := by decide +kernel
private theorem block_38 : block 38 = true := by decide +kernel
private theorem block_39 : block 39 = true := by decide +kernel
private theorem block_40 : block 40 = true := by decide +kernel
private theorem block_41 : block 41 = true := by decide +kernel
private theorem block_42 : block 42 = true := by decide +kernel
private theorem block_43 : block 43 = true := by decide +kernel
private theorem block_44 : block 44 = true := by decide +kernel
private theorem block_45 : block 45 = true := by decide +kernel
private theorem block_46 : block 46 = true := by decide +kernel
private theorem block_47 : block 47 = true := by decide +kernel
private theorem block_48 : block 48 = true := by decide +kernel
private theorem block_49 : block 49 = true := by decide +kernel
private theorem block_50 : block 50 = true := by decide +kernel
private theorem block_51 : block 51 = true := by decide +kernel
private theorem block_52 : block 52 = true := by decide +kernel
private theorem block_53 : block 53 = true := by decide +kernel
private theorem block_54 : block 54 = true := by decide +kernel
private theorem block_55 : block 55 = true := by decide +kernel
private theorem block_56 : block 56 = true := by decide +kernel
private theorem block_57 : block 57 = true := by decide +kernel
private theorem block_58 : block 58 = true := by decide +kernel
private theorem block_59 : block 59 = true := by decide +kernel
private theorem block_60 : block 60 = true := by decide +kernel
private theorem block_61 : block 61 = true := by decide +kernel
private theorem block_62 : block 62 = true := by decide +kernel
private theorem block_63 : block 63 = true := by decide +kernel
private theorem block_64 : block 64 = true := by decide +kernel
private theorem block_65 : block 65 = true := by decide +kernel
private theorem block_66 : block 66 = true := by decide +kernel
private theorem block_67 : block 67 = true := by decide +kernel
private theorem block_68 : block 68 = true := by decide +kernel
private theorem block_69 : block 69 = true := by decide +kernel
private theorem block_70 : block 70 = true := by decide +kernel
private theorem block_71 : block 71 = true := by decide +kernel
private theorem block_72 : block 72 = true := by decide +kernel
private theorem block_73 : block 73 = true := by decide +kernel
private theorem block_74 : block 74 = true := by decide +kernel
private theorem block_75 : block 75 = true := by decide +kernel
private theorem block_76 : block 76 = true := by decide +kernel
private theorem block_77 : block 77 = true := by decide +kernel
private theorem block_78 : block 78 = true := by decide +kernel
private theorem block_79 : block 79 = true := by decide +kernel
private theorem block_80 : block 80 = true := by decide +kernel
private theorem block_81 : block 81 = true := by decide +kernel
private theorem block_82 : block 82 = true := by decide +kernel
private theorem block_83 : block 83 = true := by decide +kernel
private theorem block_84 : block 84 = true := by decide +kernel
private theorem block_85 : block 85 = true := by decide +kernel
private theorem block_86 : block 86 = true := by decide +kernel
private theorem block_87 : block 87 = true := by decide +kernel
private theorem block_88 : block 88 = true := by decide +kernel
private theorem block_89 : block 89 = true := by decide +kernel
private theorem block_90 : block 90 = true := by decide +kernel
private theorem block_91 : block 91 = true := by decide +kernel
private theorem block_92 : block 92 = true := by decide +kernel
private theorem block_93 : block 93 = true := by decide +kernel
private theorem block_94 : block 94 = true := by decide +kernel
private theorem block_95 : block 95 = true := by decide +kernel
private theorem block_96 : block 96 = true := by decide +kernel
private theorem block_97 : block 97 = true := by decide +kernel
private theorem block_98 : block 98 = true := by decide +kernel
private theorem block_99 : block 99 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
private theorem allBlocks : (b : ℕ) → b<100 → block b=true
  | 0, _ => block_0
  | 1, _ => block_1
  | 2, _ => block_2
  | 3, _ => block_3
  | 4, _ => block_4
  | 5, _ => block_5
  | 6, _ => block_6
  | 7, _ => block_7
  | 8, _ => block_8
  | 9, _ => block_9
  | 10, _ => block_10
  | 11, _ => block_11
  | 12, _ => block_12
  | 13, _ => block_13
  | 14, _ => block_14
  | 15, _ => block_15
  | 16, _ => block_16
  | 17, _ => block_17
  | 18, _ => block_18
  | 19, _ => block_19
  | 20, _ => block_20
  | 21, _ => block_21
  | 22, _ => block_22
  | 23, _ => block_23
  | 24, _ => block_24
  | 25, _ => block_25
  | 26, _ => block_26
  | 27, _ => block_27
  | 28, _ => block_28
  | 29, _ => block_29
  | 30, _ => block_30
  | 31, _ => block_31
  | 32, _ => block_32
  | 33, _ => block_33
  | 34, _ => block_34
  | 35, _ => block_35
  | 36, _ => block_36
  | 37, _ => block_37
  | 38, _ => block_38
  | 39, _ => block_39
  | 40, _ => block_40
  | 41, _ => block_41
  | 42, _ => block_42
  | 43, _ => block_43
  | 44, _ => block_44
  | 45, _ => block_45
  | 46, _ => block_46
  | 47, _ => block_47
  | 48, _ => block_48
  | 49, _ => block_49
  | 50, _ => block_50
  | 51, _ => block_51
  | 52, _ => block_52
  | 53, _ => block_53
  | 54, _ => block_54
  | 55, _ => block_55
  | 56, _ => block_56
  | 57, _ => block_57
  | 58, _ => block_58
  | 59, _ => block_59
  | 60, _ => block_60
  | 61, _ => block_61
  | 62, _ => block_62
  | 63, _ => block_63
  | 64, _ => block_64
  | 65, _ => block_65
  | 66, _ => block_66
  | 67, _ => block_67
  | 68, _ => block_68
  | 69, _ => block_69
  | 70, _ => block_70
  | 71, _ => block_71
  | 72, _ => block_72
  | 73, _ => block_73
  | 74, _ => block_74
  | 75, _ => block_75
  | 76, _ => block_76
  | 77, _ => block_77
  | 78, _ => block_78
  | 79, _ => block_79
  | 80, _ => block_80
  | 81, _ => block_81
  | 82, _ => block_82
  | 83, _ => block_83
  | 84, _ => block_84
  | 85, _ => block_85
  | 86, _ => block_86
  | 87, _ => block_87
  | 88, _ => block_88
  | 89, _ => block_89
  | 90, _ => block_90
  | 91, _ => block_91
  | 92, _ => block_92
  | 93, _ => block_93
  | 94, _ => block_94
  | 95, _ => block_95
  | 96, _ => block_96
  | 97, _ => block_97
  | 98, _ => block_98
  | 99, _ => block_99
  | b+100, h => by omega

private theorem row {n : ℕ} (hn : n≤3187) : Row n := by
  have h := List.all_eq_true.mp (allBlocks (n/32) (by omega)) (n%32)
    (List.mem_range.mpr (Nat.mod_lt n (by decide)))
  have h' := of_decide_eq_true h
  have hid : n/32*32 + n%32 = n := by omega
  rw [hid] at h'
  exact h'.resolve_left (by omega)

private theorem bit_prime {p : ℕ} (hmax : p≤3187) (h2 : 2≤p) (ht : trial p=true) :
    p.Prime := by
  by_contra hn
  have hs := Nat.minFac_sq_le_self (by omega : 0 < p) hn
  have hp := Nat.minFac_prime (by omega : p ≠ 1)
  have hlt : p.minFac < 57 := by
    by_contra! h57
    have h := Nat.pow_le_pow_left h57 2
    norm_num at h
    omega
  have listed : ∀ i : Fin 57, i.val.Prime → i.val ∈ smallPrimes := by decide +kernel
  have hd := List.all_eq_true.mp ht p.minFac (listed ⟨p.minFac,hlt⟩ hp)
  have hor : p < p.minFac^2 ∨ p % p.minFac ≠ 0 := of_decide_eq_true hd
  rcases hor with h | h
  · exact (not_lt_of_ge hs) h
  · exact h (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd p))

set_option maxRecDepth 8192 in
private theorem gap_runs : ∀ i : Fin 96, OMA.S_oeis_a230443.bitRuns (2*gap i.val) ≤ 4 := by
  decide +kernel

theorem result (data : ∀ {n : ℕ}, n≤3187 → Row n)
    {n : ℕ} (hn : 1<n) (hmax : n≤3000) (hex : n≠1402) :
    0 < OMA.S_oeis_a230443.goldbachRunsCount n := by
  classical
  obtain ⟨hi,hd,hq,hpbit,hqbit⟩ := (data (show n≤3187 by omega)).2 hn hmax hex
  let d := gap (choice n)
  change d<n at hd
  change n+d≤3187 at hq
  have certified {p : ℕ} (hp : p≤3187) (hb : primeBit p=true) : p.Prime := by
    obtain ⟨h2,ht⟩ := (data hp).1 hb
    exact bit_prime hp h2 ht
  have hp := certified (show n-d≤3187 by omega) hpbit
  have hq' := certified hq hqbit
  have hr := gap_runs ⟨choice n,hi⟩
  change OMA.S_oeis_a230443.bitRuns (2*d) ≤ 4 at hr
  unfold OMA.S_oeis_a230443.goldbachRunsCount
  apply Finset.card_pos.mpr
  refine ⟨n-d, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,
    hp, ?_, by omega, ?_⟩⟩
  · rwa [show 2*n-(n-d)=n+d by omega]
  · rwa [show 2*n-2*(n-d)=2*d by omega]

end GoldbachRunsFinite

theorem OMA.solution : OMA.R_oeis_a230443_R1.H1 := by
  intro n hn hmax hex _
  exact GoldbachRunsFinite.result GoldbachRunsFinite.row hn hmax hex
