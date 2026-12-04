import OMAReductions.R_oeis_a006370_R1_H2_R1

/-!
# Reduction `oeis-a006370.R1.H2.R1.H2.R1` of `oeis-a006370.R1.H2.R1.H2` modulo `2^23 = 8388608`

Lifting the 300 surviving residue classes modulo `2^17 = 131072` in `oeis-a006370.R1.H2.R1.H2` by
6 more 2-adic bits (`64` lifts each, `19200` classes modulo `8,388,608`):
* `7506` classes (`39.09%`) have a uniform affine accelerated Collatz chain of at most `23` steps
  whose multiplier satisfies `a ≤ 2^j` and whose constant term drops strictly below `b = n % 2^23`,
  certified by `checkDropAux_sound`.
* The remaining `11694` classes are packed into four `Nat.testBit` hypotheses `H1..H4`
  partitioning the 300 mod-131072 classes into four groups of 75 (`[2746, 2839, 3024, 3085]`).
-/

namespace OMA.R_oeis_a006370_R1_H2_R1_H2_R1

open OMA.S_oeis_a006370

/-- Surviving lifts mod `2^23 = 8388608`, group 1 of 4 (`75` mod-131072 classes, `2746` surviving lifts). -/
def H1 : Prop :=
  let L : List ℕ := [49199,49263,49391,49647,49711,49903,50159,50415,50639,50671,50735,50895,50927,51311,51439,51695,51823,51919,52079,52207,52463,52527,52719,52783,52943,52975,53103,53359,53455,53487,53743,53807,53967,53999,54383,54511,54735,54831,54991,55151,55343,55503,55791,55855,55919,56015,56047,56303,56431,56559,56623,56815,56879,57039,57391,57455,57583,57903,58095,58607,58831,58927,59087,59119,59503,59599,59631,59855,59887,60111,60399,60655,60719,60879,60975]
  ∀ n : ℕ, n % 32 = 15 → n % 131072 ∈ L →
  (0xb6b1bab23eb3bea3f51db58dd591f59d08a0888080a088a0b58dd591f59df51d7ebffeeffefffefe22822202028222804050445004504440c8facefa8edac6eabf9fafffbbffbfff20282228022822207d677d476d63756441114011411101017f3f5fff77ff7ffffdfffdfcfd7ffddfeac8facefa8edac6ffbf9fafffbbffbfedac6eac8facefa8f7fff7f3f5fff77f011411101014111475647d677d476d63f51db58dd591f59dfffffffffff7ffffdd591f59df51db585044404050445004ffdfffdfcfd7ffddeac8facefa8edac6088a008a0888080a0504450045044404efa8edac6eac8facffffffffffdfffffa0888080a088a0087fff7f3f5fff77ffe7ebffeeffefffef022822202028222828222020282228029fafffbbffbfffbf0202822280228222fff77ff7fff7f3f5b58dd591f59df51df7f3f5fff77ff7ffac6eac8facefa8ed8facefa8edac6eac375647d677d476d60202822280228222fffffffffeffffffbffbfffbf9fafffbb23eb3bea3b6b1ba88080a088a008a083bea3b6b1bab23eb4011411101014111dfffffffffffffffdf51db58dd591f59fffffffffbffffff08a0888080a088a0fa8edac6eac8face4504440405044500ebffeeffefffefe73bea3b6b1bab23ebf59df51db58dd5914050445004504440ffbfffffffffffff8a0888080a088a00d591f59df51db58d80228222020282221f59df51db58dd59eac8facefa8edac6eac8facefa8edac6ffffbfffffffffff47d677d476d6375601411140114111017f3f5fff77ff7ffffffffffffffffffb0114111010141114ffffffffffffffff2020282228022822 : ℕ).testBit (L.idxOf (n % 131072) * 64 + n / 131072 % 64) = true →
  ∃ k : ℕ, collatzStep^[k] n < n

/-- Surviving lifts mod `2^23 = 8388608`, group 2 of 4 (`75` mod-131072 classes, `2839` surviving lifts). -/
def H2 : Prop :=
  let L : List ℕ := [61039,61167,61295,61487,61551,61679,61743,61935,61999,62063,62191,62575,62703,62767,62927,63183,63343,63695,63727,63983,64111,64239,64495,64623,64751,64815,65071,65231,65263,65519,65583,65647,65775,66031,66287,66543,66799,67023,67119,67279,67695,67791,67823,68047,68079,68591,68719,68815,68847,68911,69103,69167,69327,69359,69487,69679,69743,69839,69935,70127,70255,70383,70703,70895,71215,71375,71535,71727,71887,71919,72303,72399,72431,72687,72815]
  ∀ n : ℕ, n % 32 = 15 → n % 131072 ∈ L →
  (0xc8facefa8edac6eab6b1bab23eb3bea38a0888080a088a00bab23eb3bea3b6b1d677d476d637564780a088a008a088807fff7f3f5fff77ffea3b6b1bab23eb3bdf51db58dd591f5951db58dd591f59dffbbffbfffbf9fafffffffffffffff7ff91f59df51db58dd58a008a0888080a08a008a0888080a088fffdfcfd7ffddffda0888080a088a008fff7f3f5fff77ff7dac6eac8facefa8ed591f59df51db58d228222020282228059df51db58dd591fa3b6b1bab23eb3befeffffffffffffff5647d677d476d63747d677d476d63756a0888080a088a0082822280228222020677d476d6375647dffefe7ebffeeffef3b6b1bab23eb3beac8facefa8edac6ea5fff77ff7fff7f3f20282228022822207d677d476d637564f7fff7f3f5fff77ffffffeffffffffffa088a008a08880803f5fff77ff7fff7ffefe7ebffeeffeffdd591f59df51db5876d6375647d677d4c8facefa8edac6eafacefa8edac6eac86b1bab23eb3bea3b0445004504440405a8edac6eac8faceff77ff7fff7f3f5ffdd591f59df51db587ffddffdfffdfcfdf59df51db58dd5916375647d677d476d0504450045044404efa8edac6eac8facd677d476d6375647fffefe7ebffeeffe91f59df51db58dd5f3f5fff77ff7fff722020282228022820202822280228222f7ffffffffffffffffddffdfffdfcfd7ffffffffffffffff080a088a008a0888df51db58dd591f59a008a0888080a08851db58dd591f59dfeffefffefe7ebffea0888080a088a008afffbbffbfffbf9f7d476d6375647d67d591f59df51db58d3bea3b6b1bab23ebac8facefa8edac6e9df51db58dd591f5 : ℕ).testBit (L.idxOf (n % 131072) * 64 + n / 131072 % 64) = true →
  ∃ k : ℕ, collatzStep^[k] n < n

/-- Surviving lifts mod `2^23 = 8388608`, group 3 of 4 (`75` mod-131072 classes, `3024` surviving lifts). -/
def H3 : Prop :=
  let L : List ℕ := [72943,73199,73263,73423,73455,73711,73775,73839,74223,74287,74479,74991,75311,75503,75631,75887,75983,76015,76239,76495,76527,76911,77007,77039,77295,77519,77551,77871,77935,78063,78127,78319,78383,78447,78575,78895,78959,79087,79311,79407,79727,79983,80111,80367,80495,80591,80623,81007,81199,81615,81647,81903,82031,82159,82415,82479,83183,83407,83439,83503,83663,83823,84079,84207,84463,84591,84719,84847,84975,85103,85199,85231,85295,85487,85551]
  ∀ n : ℕ, n % 32 = 15 → n % 131072 ∈ L →
  (0xf51db58dd591f59d51db58dd591f59dffefe7ebffeeffefffdfcfd7ffddffdffb58dd591f59df51d0450444040504450f7f3f5fff77ff7ff591f59df51db58dd0a088a008a0888080405044500450444ff77ff7fff7f3f5ffffffeffffffffffefe7ebffeeffefffdd591f59df51db58fffbf9fafffbbffbf59df51db58dd5918222020282228022ac8facefa8edac6efffffffeffffffffc6eac8facefa8eda1f59df51db58dd59ffdfcfd7ffddffdffffffffffffeffffb1bab23eb3bea3b60888080a088a008abffbfffbf9fafffbfeeffefffefe7ebffffffffffffbfffffd7ffddffdfffdfc10101411140114110045044404050445ff7f3f5fff77ff7f76d6375647d677d44040504450045044b6b1bab23eb3bea3fa8edac6eac8facea8edac6eac8facefffffffffefffffffc6eac8facefa8eda91f59df51db58dd5ffffffffdfffffff5647d677d476d637fffbbffbfffbf9faff7fff7f3f5fff77d677d476d6375647ffddffdfffdfcfd7fbffffffffffffff4111401141110101ffffffff7fffffff01141110101411140202822280228222fffdffffffffffff2822280228222020677d476d6375647d0a088a008a088808bea3b6b1bab23eb388a008a0888080a0cfd7ffddffdfffdf1db58dd591f59df55004504440405044dd591f59df51db58591f59df51db58ddfdffffffffffffffdfcfd7ffddffdfffffffffffffffff7ffffbf9fafffbbffb22822202028222805044500450444040efffffffffffffff0445004504440405a8edac6eac8facefefffefe7ebffeeff1411140114111010d476d6375647d677fffffffff7ffffff : ℕ).testBit (L.idxOf (n % 131072) * 64 + n / 131072 % 64) = true →
  ∃ k : ℕ, collatzStep^[k] n < n

/-- Surviving lifts mod `2^23 = 8388608`, group 4 of 4 (`75` mod-131072 classes, `3085` surviving lifts). -/
def H4 : Prop :=
  let L : List ℕ := [85711,85871,86255,86511,86735,86767,87087,87279,87503,87599,87759,87919,88175,88271,88303,88559,88623,88687,88783,88815,89071,89327,89391,89647,89807,90159,90223,90607,90671,90863,91375,91631,91695,91855,92015,92271,92367,92399,92623,92783,92911,93039,93167,93423,93647,93679,93743,93807,93903,93935,94255,94319,94447,94511,94703,94831,94927,94959,95471,95535,95695,95791,96367,96463,96495,96751,96815,96879,96975,97391,97519,97583,97999,98031,98287]
  ∀ n : ℕ, n % 32 = 15 → n % 131072 ∈ L →
  (0x7ff7fff7f3f5fff78edac6eac8facefae7ebffeeffefffeffbf9fafffbbffbff0405044500450444375647d677d476d6fa8edac6eac8faceefffefe7ebffeeff8edac6eac8facefafddffdfffdfcfd7f44040504450045046eac8facefa8edacea3b6b1bab23eb3ba0888080a088a008b23eb3bea3b6b1ba3eb3bea3b6b1bab2ffffffffffffffffffbf9fafffbbffbf1411101014111401fffefe7ebffeeffefd7ffddffdfffdfcfe7ebffeeffefffeff7f3f5fff77ff7fd476d6375647d677591f59df51db58ddc8facefa8edac6eac8facefa8edac6ea0504450045044404a008a0888080a08851db58dd591f59df0445004504440405fafffbbffbfffbf9d591f59df51db58d591f59df51db58dd6d6375647d677d4704050445004504448facefa8edac6eacff7fff7f3f5fff77ffbbffbfffbf9faffefffefe7ebffeef1411140114111010c6eac8facefa8edaffffffffffffffff822202028222802277ff7fff7f3f5fffdac6eac8facefa8effeeffefffefe7eb1f59df51db58dd59feeffefffefe7ebf51db58dd591f59dfffffffffffffffdfd591f59df51db58dbea3b6b1bab23eb3ac8facefa8edac6ef77ff7fff7f3f5ffffdfcfd7ffddffdffa8edac6eac8facefe7ebffeeffefffe8edac6eac8facefadd591f59df51db5876d6375647d677d4ffbf9fafffbbffbf4040504450045044fefffffffffffffffffbbffbfffbf9faefe7ebffeeffefff0045044404050445ffffffffffffffff1140114111010141ffdfffdfcfd7ffdd1411101014111401fffffffffffffbff77d476d6375647d6bea3b6b1bab23eb3c8facefa8edac6ea : ℕ).testBit (L.idxOf (n % 131072) * 64 + n / 131072 % 64) = true →
  ∃ k : ℕ, collatzStep^[k] n < n

section Helpers

private def M1 : ℕ := 0xb6b1bab23eb3bea3f51db58dd591f59d08a0888080a088a0b58dd591f59df51d7ebffeeffefffefe22822202028222804050445004504440c8facefa8edac6eabf9fafffbbffbfff20282228022822207d677d476d63756441114011411101017f3f5fff77ff7ffffdfffdfcfd7ffddfeac8facefa8edac6ffbf9fafffbbffbfedac6eac8facefa8f7fff7f3f5fff77f011411101014111475647d677d476d63f51db58dd591f59dfffffffffff7ffffdd591f59df51db585044404050445004ffdfffdfcfd7ffddeac8facefa8edac6088a008a0888080a0504450045044404efa8edac6eac8facffffffffffdfffffa0888080a088a0087fff7f3f5fff77ffe7ebffeeffefffef022822202028222828222020282228029fafffbbffbfffbf0202822280228222fff77ff7fff7f3f5b58dd591f59df51df7f3f5fff77ff7ffac6eac8facefa8ed8facefa8edac6eac375647d677d476d60202822280228222fffffffffeffffffbffbfffbf9fafffbb23eb3bea3b6b1ba88080a088a008a083bea3b6b1bab23eb4011411101014111dfffffffffffffffdf51db58dd591f59fffffffffbffffff08a0888080a088a0fa8edac6eac8face4504440405044500ebffeeffefffefe73bea3b6b1bab23ebf59df51db58dd5914050445004504440ffbfffffffffffff8a0888080a088a00d591f59df51db58d80228222020282221f59df51db58dd59eac8facefa8edac6eac8facefa8edac6ffffbfffffffffff47d677d476d6375601411140114111017f3f5fff77ff7ffffffffffffffffffb0114111010141114ffffffffffffffff2020282228022822
private def M2 : ℕ := 0xc8facefa8edac6eab6b1bab23eb3bea38a0888080a088a00bab23eb3bea3b6b1d677d476d637564780a088a008a088807fff7f3f5fff77ffea3b6b1bab23eb3bdf51db58dd591f5951db58dd591f59dffbbffbfffbf9fafffffffffffffff7ff91f59df51db58dd58a008a0888080a08a008a0888080a088fffdfcfd7ffddffda0888080a088a008fff7f3f5fff77ff7dac6eac8facefa8ed591f59df51db58d228222020282228059df51db58dd591fa3b6b1bab23eb3befeffffffffffffff5647d677d476d63747d677d476d63756a0888080a088a0082822280228222020677d476d6375647dffefe7ebffeeffef3b6b1bab23eb3beac8facefa8edac6ea5fff77ff7fff7f3f20282228022822207d677d476d637564f7fff7f3f5fff77ffffffeffffffffffa088a008a08880803f5fff77ff7fff7ffefe7ebffeeffeffdd591f59df51db5876d6375647d677d4c8facefa8edac6eafacefa8edac6eac86b1bab23eb3bea3b0445004504440405a8edac6eac8faceff77ff7fff7f3f5ffdd591f59df51db587ffddffdfffdfcfdf59df51db58dd5916375647d677d476d0504450045044404efa8edac6eac8facd677d476d6375647fffefe7ebffeeffe91f59df51db58dd5f3f5fff77ff7fff722020282228022820202822280228222f7ffffffffffffffffddffdfffdfcfd7ffffffffffffffff080a088a008a0888df51db58dd591f59a008a0888080a08851db58dd591f59dfeffefffefe7ebffea0888080a088a008afffbbffbfffbf9f7d476d6375647d67d591f59df51db58d3bea3b6b1bab23ebac8facefa8edac6e9df51db58dd591f5
private def M3 : ℕ := 0xf51db58dd591f59d51db58dd591f59dffefe7ebffeeffefffdfcfd7ffddffdffb58dd591f59df51d0450444040504450f7f3f5fff77ff7ff591f59df51db58dd0a088a008a0888080405044500450444ff77ff7fff7f3f5ffffffeffffffffffefe7ebffeeffefffdd591f59df51db58fffbf9fafffbbffbf59df51db58dd5918222020282228022ac8facefa8edac6efffffffeffffffffc6eac8facefa8eda1f59df51db58dd59ffdfcfd7ffddffdffffffffffffeffffb1bab23eb3bea3b60888080a088a008abffbfffbf9fafffbfeeffefffefe7ebffffffffffffbfffffd7ffddffdfffdfc10101411140114110045044404050445ff7f3f5fff77ff7f76d6375647d677d44040504450045044b6b1bab23eb3bea3fa8edac6eac8facea8edac6eac8facefffffffffefffffffc6eac8facefa8eda91f59df51db58dd5ffffffffdfffffff5647d677d476d637fffbbffbfffbf9faff7fff7f3f5fff77d677d476d6375647ffddffdfffdfcfd7fbffffffffffffff4111401141110101ffffffff7fffffff01141110101411140202822280228222fffdffffffffffff2822280228222020677d476d6375647d0a088a008a088808bea3b6b1bab23eb388a008a0888080a0cfd7ffddffdfffdf1db58dd591f59df55004504440405044dd591f59df51db58591f59df51db58ddfdffffffffffffffdfcfd7ffddffdfffffffffffffffff7ffffbf9fafffbbffb22822202028222805044500450444040efffffffffffffff0445004504440405a8edac6eac8facefefffefe7ebffeeff1411140114111010d476d6375647d677fffffffff7ffffff
private def M4 : ℕ := 0x7ff7fff7f3f5fff78edac6eac8facefae7ebffeeffefffeffbf9fafffbbffbff0405044500450444375647d677d476d6fa8edac6eac8faceefffefe7ebffeeff8edac6eac8facefafddffdfffdfcfd7f44040504450045046eac8facefa8edacea3b6b1bab23eb3ba0888080a088a008b23eb3bea3b6b1ba3eb3bea3b6b1bab2ffffffffffffffffffbf9fafffbbffbf1411101014111401fffefe7ebffeeffefd7ffddffdfffdfcfe7ebffeeffefffeff7f3f5fff77ff7fd476d6375647d677591f59df51db58ddc8facefa8edac6eac8facefa8edac6ea0504450045044404a008a0888080a08851db58dd591f59df0445004504440405fafffbbffbfffbf9d591f59df51db58d591f59df51db58dd6d6375647d677d4704050445004504448facefa8edac6eacff7fff7f3f5fff77ffbbffbfffbf9faffefffefe7ebffeef1411140114111010c6eac8facefa8edaffffffffffffffff822202028222802277ff7fff7f3f5fffdac6eac8facefa8effeeffefffefe7eb1f59df51db58dd59feeffefffefe7ebf51db58dd591f59dfffffffffffffffdfd591f59df51db58dbea3b6b1bab23eb3ac8facefa8edac6ef77ff7fff7f3f5ffffdfcfd7ffddffdffa8edac6eac8facefe7ebffeeffefffe8edac6eac8facefadd591f59df51db5876d6375647d677d4ffbf9fafffbbffbf4040504450045044fefffffffffffffffffbbffbfffbf9faefe7ebffeeffefff0045044404050445ffffffffffffffff1140114111010141ffdfffdfcfd7ffdd1411101014111401fffffffffffffbff77d476d6375647d6bea3b6b1bab23eb3c8facefa8edac6ea

private def G1 : List ℕ := [49199,49263,49391,49647,49711,49903,50159,50415,50639,50671,50735,50895,50927,51311,51439,51695,51823,51919,52079,52207,52463,52527,52719,52783,52943,52975,53103,53359,53455,53487,53743,53807,53967,53999,54383,54511,54735,54831,54991,55151,55343,55503,55791,55855,55919,56015,56047,56303,56431,56559,56623,56815,56879,57039,57391,57455,57583,57903,58095,58607,58831,58927,59087,59119,59503,59599,59631,59855,59887,60111,60399,60655,60719,60879,60975]
private def G2 : List ℕ := [61039,61167,61295,61487,61551,61679,61743,61935,61999,62063,62191,62575,62703,62767,62927,63183,63343,63695,63727,63983,64111,64239,64495,64623,64751,64815,65071,65231,65263,65519,65583,65647,65775,66031,66287,66543,66799,67023,67119,67279,67695,67791,67823,68047,68079,68591,68719,68815,68847,68911,69103,69167,69327,69359,69487,69679,69743,69839,69935,70127,70255,70383,70703,70895,71215,71375,71535,71727,71887,71919,72303,72399,72431,72687,72815]
private def G3 : List ℕ := [72943,73199,73263,73423,73455,73711,73775,73839,74223,74287,74479,74991,75311,75503,75631,75887,75983,76015,76239,76495,76527,76911,77007,77039,77295,77519,77551,77871,77935,78063,78127,78319,78383,78447,78575,78895,78959,79087,79311,79407,79727,79983,80111,80367,80495,80591,80623,81007,81199,81615,81647,81903,82031,82159,82415,82479,83183,83407,83439,83503,83663,83823,84079,84207,84463,84591,84719,84847,84975,85103,85199,85231,85295,85487,85551]
private def G4 : List ℕ := [85711,85871,86255,86511,86735,86767,87087,87279,87503,87599,87759,87919,88175,88271,88303,88559,88623,88687,88783,88815,89071,89327,89391,89647,89807,90159,90223,90607,90671,90863,91375,91631,91695,91855,92015,92271,92367,92399,92623,92783,92911,93039,93167,93423,93647,93679,93743,93807,93903,93935,94255,94319,94447,94511,94703,94831,94927,94959,95471,95535,95695,95791,96367,96463,96495,96751,96815,96879,96975,97391,97519,97583,97999,98031,98287]

private lemma groups_eq : ([49199,49263,49391,49647,49711,49903,50159,50415,50639,50671,50735,50895,50927,51311,51439,51695,51823,51919,52079,52207,52463,52527,52719,52783,52943,52975,53103,53359,53455,53487,53743,53807,53967,53999,54383,54511,54735,54831,54991,55151,55343,55503,55791,55855,55919,56015,56047,56303,56431,56559,56623,56815,56879,57039,57391,57455,57583,57903,58095,58607,58831,58927,59087,59119,59503,59599,59631,59855,59887,60111,60399,60655,60719,60879,60975,61039,61167,61295,61487,61551,61679,61743,61935,61999,62063,62191,62575,62703,62767,62927,63183,63343,63695,63727,63983,64111,64239,64495,64623,64751,64815,65071,65231,65263,65519,65583,65647,65775,66031,66287,66543,66799,67023,67119,67279,67695,67791,67823,68047,68079,68591,68719,68815,68847,68911,69103,69167,69327,69359,69487,69679,69743,69839,69935,70127,70255,70383,70703,70895,71215,71375,71535,71727,71887,71919,72303,72399,72431,72687,72815,72943,73199,73263,73423,73455,73711,73775,73839,74223,74287,74479,74991,75311,75503,75631,75887,75983,76015,76239,76495,76527,76911,77007,77039,77295,77519,77551,77871,77935,78063,78127,78319,78383,78447,78575,78895,78959,79087,79311,79407,79727,79983,80111,80367,80495,80591,80623,81007,81199,81615,81647,81903,82031,82159,82415,82479,83183,83407,83439,83503,83663,83823,84079,84207,84463,84591,84719,84847,84975,85103,85199,85231,85295,85487,85551,85711,85871,86255,86511,86735,86767,87087,87279,87503,87599,87759,87919,88175,88271,88303,88559,88623,88687,88783,88815,89071,89327,89391,89647,89807,90159,90223,90607,90671,90863,91375,91631,91695,91855,92015,92271,92367,92399,92623,92783,92911,93039,93167,93423,93647,93679,93743,93807,93903,93935,94255,94319,94447,94511,94703,94831,94927,94959,95471,95535,95695,95791,96367,96463,96495,96751,96815,96879,96975,97391,97519,97583,97999,98031,98287] : List ℕ) = G1 ++ G2 ++ G3 ++ G4 := by
  decide +kernel

private def T (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

private lemma T_eq_collatzStep (m : ℕ) : ∃ d : ℕ, collatzStep^[d] m = T m := by
  unfold T
  by_cases h : m % 2 = 0
  · refine ⟨1, ?_⟩
    simp [collatzStep, Nat.even_iff.mpr h, h]
  · refine ⟨2, ?_⟩
    have hodd : ¬ Even m := by rw [Nat.even_iff]; exact h
    have heven : Even (3 * m + 1) := by rw [Nat.even_iff]; omega
    simp [Function.iterate_succ_apply', collatzStep, hodd, heven, h]

private lemma accelerated_iterate (n : ℕ) : ∀ j : ℕ, ∃ k : ℕ, collatzStep^[k] n = T^[j] n
  | 0 => ⟨0, rfl⟩
  | j + 1 => by
    obtain ⟨k, hk⟩ := accelerated_iterate n j
    obtain ⟨d, hd⟩ := T_eq_collatzStep (T^[j] n)
    refine ⟨d + k, ?_⟩
    rw [Function.iterate_add_apply, hk, hd, Function.iterate_succ_apply']

private lemma T_step (a x cur : ℕ) :
    T (2 * (a * x) + cur) = (if cur % 2 == 0 then a else 3 * a) * x + T cur := by
  unfold T
  by_cases h : cur % 2 = 0
  · have h2 : (2 * (a * x) + cur) % 2 = 0 := by omega
    simp [h, h2]
    omega
  · have h2 : (2 * (a * x) + cur) % 2 ≠ 0 := by omega
    have hbeq : (cur % 2 == 0) = false := beq_false_of_ne h
    simp only [h, h2, hbeq, ite_false, Bool.false_eq_true]
    rw [show 3 * (2 * (a * x) + cur) + 1 = (3 * cur + 1) + 2 * (3 * a * x) by ring,
      Nat.add_mul_div_left _ _ (by decide), add_comm]

private def checkDropAux (b : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | fuel + 1, j, a, cur =>
    if 0 < j && cur < b && a ≤ 2 ^ j then true
    else
      let a' := if cur % 2 == 0 then a else 3 * a
      let cur' := T cur
      checkDropAux b fuel (j + 1) a' cur'

private lemma checkDropAux_sound (e b : ℕ) : ∀ fuel j a cur : ℕ,
    j + fuel = e + 1 →
    cur = T^[j] b →
    (∀ x : ℕ, T^[j] (2 ^ j * x + b) = a * x + cur) →
    checkDropAux b fuel j a cur = true →
    ∃ j' ≤ e, T^[j'] b < b ∧ ∀ x : ℕ, T^[j'] (2 ^ j' * x + b) ≤ 2 ^ j' * x + T^[j'] b
  | 0, _, _, _, _, _, _, h => by simp [checkDropAux] at h
  | fuel + 1, j, a, cur, hsum, hcur, haff, h => by
    unfold checkDropAux at h
    by_cases hc : (0 < j && cur < b && a ≤ 2 ^ j) = true
    · rw [if_pos hc] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      refine ⟨j, by omega, hcur ▸ hc.1.2, fun x => ?_⟩
      rw [haff x, hcur]
      exact Nat.add_le_add_right (Nat.mul_le_mul_right x hc.2) _
    · rw [if_neg hc] at h
      refine checkDropAux_sound e b fuel (j + 1) (if cur % 2 == 0 then a else 3 * a) (T cur)
        (by omega) ?_ (fun x => ?_) h
      · rw [Function.iterate_succ_apply', hcur]
      · rw [Function.iterate_succ_apply', pow_succ',
          show 2 * 2 ^ j * x + b = 2 ^ j * (2 * x) + b by ring,
          haff (2 * x), show a * (2 * x) + cur = 2 * (a * x) + cur by ring]
        exact T_step a x cur

private lemma forward_descent_23 {n : ℕ}
    (hc : checkDropAux (n % 2 ^ 23) 24 0 1 (n % 2 ^ 23) = true) :
    ∃ k : ℕ, collatzStep^[k] n < n := by
  let b := n % 2 ^ 23
  let q := n / 2 ^ 23
  have hn : 2 ^ 23 * q + b = n := Nat.div_add_mod n (2 ^ 23)
  obtain ⟨j', hj', hdrop, hbound⟩ := checkDropAux_sound 23 b 24 0 1 b rfl rfl (by simp) hc
  let x := 2 ^ (23 - j') * q
  have hx : 2 ^ j' * x + b = n := by
    dsimp [x]
    rw [← Nat.mul_assoc, ← pow_add, show j' + (23 - j') = 23 by omega]
    exact hn
  have hle := hbound x
  rw [hx] at hle
  have hlt : T^[j'] n < n := by
    calc T^[j'] n ≤ 2 ^ j' * x + T^[j'] b := hle
      _ < 2 ^ j' * x + b := Nat.add_lt_add_left hdrop _
      _ = n := hx
  obtain ⟨k, hk⟩ := accelerated_iterate n j'
  exact ⟨k, hk ▸ hlt⟩

private def checkClass (mask c0 idx : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | rem + 1, q =>
    (mask.testBit (idx * 64 + q) || checkDropAux (c0 + 131072 * q) 24 0 1 (c0 + 131072 * q)) &&
    checkClass mask c0 idx rem (q + 1)

private def checkGroup (mask : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | idx, c0 :: cs =>
    checkClass mask c0 idx 64 0 && checkGroup mask (idx + 1) cs

private lemma checkClass_sound (mask c0 idx : ℕ) :
    ∀ rem q : ℕ,
    checkClass mask c0 idx rem q = true →
    ∀ q' : ℕ, q ≤ q' → q' < q + rem →
      mask.testBit (idx * 64 + q') = true ∨
        checkDropAux (c0 + 131072 * q') 24 0 1 (c0 + 131072 * q') = true
  | 0, _, _, _, hq1, hq2 => by omega
  | rem + 1, q, hchk, q', hq1, hq2 => by
    change ((mask.testBit (idx * 64 + q) ||
      checkDropAux (c0 + 131072 * q) 24 0 1 (c0 + 131072 * q)) &&
      checkClass mask c0 idx rem (q + 1)) = true at hchk
    rcases Bool.and_eq_true_iff.mp hchk with ⟨hhead, htail⟩
    rcases eq_or_lt_of_le hq1 with rfl | hgt
    · exact Bool.or_eq_true_iff.mp hhead
    · exact checkClass_sound mask c0 idx rem (q + 1) htail q' (by omega) (by omega)

private lemma checkGroup_sound (mask : ℕ) :
    ∀ (idx : ℕ) (gs : List ℕ),
    checkGroup mask idx gs = true →
    ∀ x ∈ gs, ∀ q < 64,
      mask.testBit ((idx + gs.idxOf x) * 64 + q) = true ∨
        checkDropAux (x + 131072 * q) 24 0 1 (x + 131072 * q) = true
  | _, [], _, _, hx, _, _ => by cases hx
  | idx, c0 :: cs, hchk, x, hx, q, hq => by
    change (checkClass mask c0 idx 64 0 && checkGroup mask (idx + 1) cs) = true at hchk
    rcases Bool.and_eq_true_iff.mp hchk with ⟨hhead, htail⟩
    by_cases heq : c0 = x
    · subst heq
      rw [List.idxOf_cons_self, Nat.add_zero]
      exact checkClass_sound mask c0 idx 64 0 hhead q (Nat.zero_le _) hq
    · have hx' : x ∈ cs := (List.mem_cons.mp hx).resolve_left (Ne.symm heq)
      rw [List.idxOf_cons_ne _ heq, show idx + (cs.idxOf x + 1) = (idx + 1) + cs.idxOf x by omega]
      exact checkGroup_sound mask (idx + 1) cs htail x hx' q hq

private lemma group1_ok : checkGroup M1 0 G1 = true := by decide +kernel
private lemma group2_ok : checkGroup M2 0 G2 = true := by decide +kernel
private lemma group3_ok : checkGroup M3 0 G3 = true := by decide +kernel
private lemma group4_ok : checkGroup M4 0 G4 = true := by decide +kernel

private lemma solve_group {n mask : ℕ} {gs : List ℕ}
    (h32 : n % 32 = 15)
    (hmem : n % 131072 ∈ gs)
    (hchk : checkGroup mask 0 gs = true)
    (hh : ∀ n' : ℕ, n' % 32 = 15 → n' % 131072 ∈ gs →
      mask.testBit (gs.idxOf (n' % 131072) * 64 + n' / 131072 % 64) = true →
      ∃ k : ℕ, collatzStep^[k] n' < n') :
    ∃ k : ℕ, collatzStep^[k] n < n := by
  have hq : n / 131072 % 64 < 64 := Nat.mod_lt _ (by norm_num)
  have hres := checkGroup_sound mask 0 gs hchk (n % 131072) hmem (n / 131072 % 64) hq
  rw [Nat.zero_add] at hres
  rcases hres with hbit | hdrop
  · exact hh n h32 hmem hbit
  · have hsplit : n % 131072 + 131072 * (n / 131072 % 64) = n % 2 ^ 23 := by omega
    rw [hsplit] at hdrop
    exact forward_descent_23 hdrop

end Helpers

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a006370_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 n h32 hmem
  have hmem' : n % 131072 ∈ G1 ++ G2 ++ G3 ++ G4 := groups_eq ▸ hmem
  simp only [List.mem_append] at hmem'
  rcases hmem' with ((m1 | m2) | m3) | m4
  · exact solve_group h32 m1 group1_ok h1
  · exact solve_group h32 m2 group2_ok h2
  · exact solve_group h32 m3 group3_ok h3
  · exact solve_group h32 m4 group4_ok h4

end OMA.R_oeis_a006370_R1_H2_R1_H2_R1
