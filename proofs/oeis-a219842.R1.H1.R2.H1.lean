import OMAReductions.R_oeis_a219842_R1_H1_R2

/-!
A finite verification of Zhi-Wei Sun's prime representation in OEIS A219842.
For each n, search for x between 1 and 148 such that 2*x*(n-x)+1 is
coprime to a common multiple of 1 through 18000. The square root of every
candidate is below 18000, so this test certifies primality.
Credit: @mattdax. Reference: https://oeis.org/A219842
-/

namespace A219842Window

private def Represents (n : ℕ) : Prop :=
  ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ n = x + y ∧ (2*x*y+1).Prime

-- L is a common multiple of the integers 1 through 18000.
private def commonMultiple : ℕ := 0x3b8a4b48e68812f408e3ec6a931d6b7f401e4ccde58106034b68e23c3d7ada07e0a38874ce18c83d6428cd288df4c6ab779268b34cc45cf5b4e8b2d5f60ff16c6bf16d8379fee9ac5b48a38e890572ef2ac0a24dff5fc81894950d3c9eb71dd85c18d8f8d5e3f2a520d633a588a3cf719fe866f17d47d886e0575e5048261083a3c909d4ce7127e81e125ca4e404b888552e39c4124c5230fab5193c98eeba08bd5f68d6fc2e7f7de2e957ca481e7c9f5d011a72bcf5649c03b196cfb8a447cadc09300012f628d55edb934862b974e7ba7cc53ade6db6192f178d3e852e0e97e61cb76027871b19cbf69ea055ce062a3e7fd3653570c50740e923c8bdad7a6acef81c387cfe07dc44e11fd3f942af4bfde2e5712df1c9f4a126f8bba7c35c2034c41b39448f2faf05bb938b543145028903df740a3cacebdbe70e8521795db7d4518872664e5e475c123676c3643de692c51b4b24f5e109d1c3876f13987357bd7bbc5295511b45efac1407e7551202e7613b37e8489ee863c27b0b9d9e9fc7eca0edba5e2654a16f9b34874d31503effefb80e01e947e25b5d7a5509b2971194375541a23da64377bdd57d1569f337e93c9ea2f0d5be71dfa8cde338a96afdaaa6bfad2b73e4b940fe48a5070b1fe740b9e5d44127fdfad565106bcd4321fdeabe1443349abf40d50dead06d5220bad6e3b1120c3ed81701a99193bf065b63bbdc9a44cbd1d6d491269cacfce80753a1379562101d6ca6a1808826661383411c3f55be2b8c2f06ad853e617e6b8228287cfc9f261f840676310199d866d27229c20abd83acdd856534bf20bb42d5e265b95828ba85c660845d7026332ed5cb980fff121c58060a3ab7b8dc603ef502c59ba43b9e5022615b736ec1b0592636a0b346aa13b3d9ce259e76c987cf94b65f2dcca8aca1959d4a5731ab76eb02826a13aa0bb12c415a9c44cf2c8b5f7f53d5e8bccf1f02a78af4f9ae6f4b2b277d85fe8bae414b3ba60f74073ee4b64690f04e6fa6a1e80d49c39959576c7de82d1058ef7cd05b55d0f9346aaee84dccb4d9ead2b829503bc046a6892e8ab08a3b75f396e8b1b8f602129e653726ac9d136523268853684fb3b037bb4e623e3441e8b109784f8fe71d47a24f56326fc9a3c574fe31b4d6a3e375bd0dfa13a02d533f746520c3a6c38ffdec7d560bb9ac829dfc5e4a1b737a34faee6966facfba3838a55d6bf676571dae32bc596fa9707db260ca47793ec6e3f18569fc99c70e1a5abc0cfe36b7ea7958a0a795820ab2625c6cfe12524abd189a7b83c8fbc4e7cf4f91aa3a90653926a8916cc0e44557080b8cab40cea69cd26544fc44bdc9da3c59aa162927158a1b4eb8ecc4cf0a84b850528cb624541650ec832131df158fcd79d902a035412f9e3f9f4380dfc4eda544de5116d43abe17d66f0a4a0651d5d0b82a79edf84cab8b64ff19fcac20a4f9b40a1c30ff4c8c3c1457362f6bcaa8672ee335095644e28efd90e79da0468ef6aee1524eab37b44c3f1d8ae476d18bfb69f567710c39cc0e10b77d5ef5e8b8dc3fc231a52356bfe01b0d20ca78356a3ea4217bd3fbf6db34a3f08c84a7ed6674e4e2d4ede956c8988cd2bdfc2399eff4572d5d9422562eb8d7bb8cd3c61c0b103ab3f29d280c6ad8914d1a45c5e7008c86bc1ae8947edf9dc48481a84fa903779f76520a4701b631cb5a720681a065d9e6ac36ae2cc933a3fce7b16a4791a684c0d6230d983499a5c186bf8fccd1e0636bb479c79e243b6ce7b72f43bc78a0f49775c87d96ac38bd69be2e83a9b8feb85b7bfdbe026a09f637a3bad2b5f197cd91ebfcd30e281c76cf595828518477f6c991a3c59ef1cea7f1161ec4aecfc6ce604caadd2b072279ddd15c860dad3cbfa96c04efca0ae6f2a52ab9170ceb4d637e0dd0d1b8929b7c294d9605f6123151968197bf0872c57051572fc984f31f05c63133029500437ca103756a860aea5302e6b38d31ca881175395934b2b3715b4bdb3ea6254c8aa9d952edf9e68414d78511f40a51a69567aab83b43c1f1197676732aa2dbdb06deb23e9950ceac809a4f946aa1a96a8332ebcb8cc89fcb2512a091cd74ff4b523cead60d1f727d6b8c8a3e399e488182325af334a408db553fb126545c954216f0f904abbd43e8d0109462807bbdccceb02d07762f38292ec34b2fcf1827107d8a8713972de403e9c36fa927f07ffba16558f4c7b5bf6f07622332122d2e4c2233d3728e8bee36ccf27f4567d7650b25e3170b9a7d87f754ff102a01fcae4280308845628410c0c4f4fd22a57b6a4201527dbd2e637085127f03174f45268b4b90479d99805af6ea112f114ad228b33d01c63d3153fb747d4ae1d64f6e38b37a57af4a2458ff69012c3d3289c2465349b1dadb4f45282bc75186914283b95d68752feed3fc6ea8aa866ff00b0a3c71d47b2f7bc14da4d457d4e996fa94a2c73878c510cc3b204f7477bb6260e456302decc934e55d8fa0117e2915ae3c6fafd369eb15efb83d665024e5a6bc2817863f6d407e07afcd75da768eb278cd6a07f0cd676a2ddbd265719f531e3607c81946ea7c76cf6d997109d385cb7fe9e48578b95a8343f76b8d2d9926820547d6aa86a973b8ea991641df8d76a6984c68dc0bb300c8d5aa399018185c63d5fa6dddf262b421fcf1077997530c3b3f33d2a684b09c0ff3029c387442428ab78379bf0a5cdfee2bdb093b3c6c5b94eaa110843a65ab78993262fa0aaf5f1effb1f28e365dbb780fbf70b4ed6bbeeb30210fb4e9faf27cddd38c3fb7666e3d82944cb974e2feef71c1418f76c740ba74f554beb17071282006ee44cd33a2e1aa4449af9063383fa8e68ee9fb056fd07769199a02c90fb57f91558eac722e692b8bc721af4a531a31b38b56e59bf30f9a310d6ed3e7f3f6bc6539af0d36bba22f835fb6513163a6660a73ddbc9b5234bcd8b85292a9237315da71268e23e5ed4caaef75184e8f12191e7029fb0a4993a487662e07a2db8128a8b4d0f65c6622072846c30d1b08c5e934e41f3664803ad3e2996e20fe3f9374186eedbfed22272561f61d056c12332c6982a4748645be002403b214c322f2f4e8c5bb03a26d7c60a566102d2820b769c495d61915704b81383b9e9f691224f984a8b66899630e9f07e079f9d649cee1641a21831396acfd23caf94721ef694faf0c88dc24418d02b8e22224dac0f0836ab1ca662a4faae9039715963452db0d794ee525c4a5d19c29dde9550ef382ffc1dbf1613331ecaac91f279519bd1934d3158af1ec54fb6ae04455058298a3dedf51afefc7c623b786dc823164fa2457d14b329e5ec75a903aeaf34f126c11c99aab63fb5f7aa4a6e3a5a5bd15f51c7af956ef363d9add9ee6edaca41803c713cba0d823a694b77c19507eb5a176b06523d6b3f67dbf7380e9a659bc39da7836cc8a1b17c7bd24dea84347758c171111290f823db451a37a98ef69219fb92745c1119409a3faad3ea16e4787b186d7bcfa52ce70f7e7c13ff46fc8bb96fcfd9e3e27199fbfd9f53b4807f94b8d6e78e8937d788f605aee2719765fa5f0c0bd8e688b385bb760e2541fad6fc1e2f1fe7fca9799780da4ec6f764ad389fbcaa554d7f0376ca1b5ddc2a55ad3737e4c0e8f6b0c65e0f95f23729edb94b081da0b939cfe9adf135bf6225b355302d5686a8448662b57b9e54d87652cc79c54668d138025321e5aa8dd62e07243d21a33fdde3c61fc75bc8202769ddf4e9d5262bf7a8de23c27763f5e1d4db3103fa89bcfa9a27dcc61be9ebe781a2f6de47f5f78a13f451cde93a37dde8346775aac4cb67b32a49cccb328ea5f85a7e7f4297815614fdf507e102fad8d63e84e5c4d1b476f29aabd8bc788c7f0ab823a5c0e261f0a19b58d5a572ca2442bf05863d665563088b292bd170e9725d7ecfcbb09e0402d8df2cc9b335bbbc0739a12e3adaa40ddfd2ee87ae62c01fca33a1bbfa87e39933678242fea062f4d440e8aaa860c7c1edc8e587232d2623a0e7fb3465756b9eba8e8f84e50702bd73e613aa310cbafcade16730b95c2abc9960751406bf3967d0b22a3f3eebc1d05d583d13e23a4eebb73a923afe4556b640d00232019851e52dfa8005ccd1eea53652498551c898c4898a407241e188937032d1951a0143e7d1c8b48983cc44ff734f8a251313506deaa259ce2f54fb84c5b3153a59757e977454202cf17498d63d52a6f0036d302b7435d63510ecdcb4fabac6d6045d639296bf8fe8d49e861509a071bdbf5f0b2364dabcb76bc3849988bd2cbace7b04e07f019f4d906e30c1897d6ebb2dca6ba53ed48f3d16c0194fd0b51238f629709e6afb8ff1077971a7745e38b4348021ebab374026a48d06911a4848d57aba3c576870167fa5012915d22cc9e3e60de0bf162ccc4fe1bd560c6af4d6df7b1585a599856b537b54cf19d5c513ceba5bf361f8ce61e64319241d15924bacb8b180ee628f80f364a4f5651bea6fc52782af3de62be6601ceeb188dfd03390d7cc470735c6727520bbdd16263630d406be58a905dcf51ec54cd1b3dba9cffa3ba2c28c035288ba84000

private def every (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, lo => f lo
  | d+1, lo => every f d lo && every f d (lo + 2^d)

private theorem every_sound {f : ℕ → Bool} (d lo i : ℕ)
    (hi : i < 2^d) (h : every f d lo = true) : f (lo+i) = true := by
  induction d generalizing lo i with
  | zero =>
    have : i = 0 := by simpa using hi
    simpa [this, every] using h
  | succ d ih =>
    obtain ⟨left, right⟩ := Bool.and_eq_true_iff.mp h
    by_cases hl : i < 2^d
    · exact ih lo i hl left
    · have bound : i - 2^d < 2^d := by rw [pow_succ] at hi; omega
      have eq : lo + i = (lo + 2^d) + (i - 2^d) := by omega
      rw [eq]
      exact ih _ _ bound right

private def dividesCommon (m : ℕ) : Bool :=
  m == 0 || 18000 < m || commonMultiple % m == 0

set_option maxHeartbeats 2000000 in
private theorem checkedCommon : every dividesCommon 15 0 = true := by decide +kernel

private theorem small_dvd {m : ℕ} (hm : 0 < m) (hb : m ≤ 18000) :
    m ∣ commonMultiple := by
  have h := every_sound 15 0 m (by norm_num; omega) checkedCommon
  simpa [dividesCommon, Nat.ne_of_gt hm, Nat.not_lt.mpr hb, Nat.dvd_iff_mod_eq_zero] using h


private theorem prime_of_gcd {p : ℕ} (hp : 1 < p) (hb : p < 18000^2)
    (hg : Nat.gcd commonMultiple p = 1) : p.Prime := by
  by_contra hn
  have hs := Nat.minFac_sq_le_self (by omega : 0 < p) hn
  have hm : p.minFac ≤ 18000 := by
    by_contra! H
    have := Nat.pow_le_pow_left (show 18000 ≤ p.minFac by omega) 2
    omega
  have prime := Nat.minFac_prime (by omega : p ≠ 1)
  have hd := Nat.dvd_gcd (small_dvd prime.pos hm) (Nat.minFac_dvd p)
  rw [hg] at hd
  exact prime.ne_one (Nat.dvd_one.mp hd)

private def search (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel+1, x => Nat.gcd commonMultiple (2*x*(n-x)+1) == 1 || search n fuel (x+1)

private theorem search_sound {n : ℕ} (lo : 2000 < n) (hi : n ≤ 1000000)
    (fuel x : ℕ) (pos : 0 < x) (bound : x + fuel ≤ 149)
    (h : search n fuel x = true) : Represents n := by
  induction fuel generalizing x with
  | zero => simp [search] at h
  | succ fuel ih =>
    rcases Bool.or_eq_true_iff.mp h with first | rest
    · have hx : x ≤ 148 := by omega
      have hy : 0 < n-x := by omega
      have hprod : 0 < 2*x*(n-x) := Nat.mul_pos (Nat.mul_pos (by decide) pos) hy
      have hp : 1 < 2*x*(n-x)+1 := by omega
      have hb := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hx) (show n-x ≤ 1000000 by omega)
      refine ⟨x, n-x, pos, by omega, by omega, prime_of_gcd hp ?_ (eq_of_beq first)⟩
      norm_num at hb ⊢
      omega
    · exact ih (x+1) (by omega) (by omega) rest

private def found (n : ℕ) : Bool := search n 148 1

private def Covers (a b : ℕ) : Prop :=
  ∀ n, a ≤ n → n < b → found n = true

private theorem checkedRange (a : ℕ) (ok : every found 12 a = true) : Covers a (a+4096) := by
  intro n lo hi
  have h := every_sound 12 a (n-a) (by norm_num; omega) ok
  simpa [Nat.add_sub_of_le lo] using h

private theorem join {a b c d : ℕ} (overlap : c ≤ b)
    (left : Covers a b) (right : Covers c d) : Covers a d := by
  intro n hlo hhi
  by_cases h : n < b
  · exact left n hlo h
  · exact right n (by omega) hhi

-- Independent kernel computations keep each individual range check small.

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r2001 : Covers 2001 6097 := checkedRange 2001 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r6097 : Covers 6097 10193 := checkedRange 6097 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r10193 : Covers 10193 14289 := checkedRange 10193 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r14289 : Covers 14289 18385 := checkedRange 14289 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r18385 : Covers 18385 22481 := checkedRange 18385 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r22481 : Covers 22481 26577 := checkedRange 22481 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r26577 : Covers 26577 30673 := checkedRange 26577 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r30673 : Covers 30673 34769 := checkedRange 30673 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r34769 : Covers 34769 38865 := checkedRange 34769 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r38865 : Covers 38865 42961 := checkedRange 38865 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r42961 : Covers 42961 47057 := checkedRange 42961 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r47057 : Covers 47057 51153 := checkedRange 47057 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r51153 : Covers 51153 55249 := checkedRange 51153 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r55249 : Covers 55249 59345 := checkedRange 55249 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r59345 : Covers 59345 63441 := checkedRange 59345 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r63441 : Covers 63441 67537 := checkedRange 63441 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r67537 : Covers 67537 71633 := checkedRange 67537 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r71633 : Covers 71633 75729 := checkedRange 71633 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r75729 : Covers 75729 79825 := checkedRange 75729 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r79825 : Covers 79825 83921 := checkedRange 79825 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r83921 : Covers 83921 88017 := checkedRange 83921 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r88017 : Covers 88017 92113 := checkedRange 88017 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r92113 : Covers 92113 96209 := checkedRange 92113 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r96209 : Covers 96209 100305 := checkedRange 96209 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r100305 : Covers 100305 104401 := checkedRange 100305 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r104401 : Covers 104401 108497 := checkedRange 104401 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r108497 : Covers 108497 112593 := checkedRange 108497 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r112593 : Covers 112593 116689 := checkedRange 112593 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r116689 : Covers 116689 120785 := checkedRange 116689 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r120785 : Covers 120785 124881 := checkedRange 120785 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r124881 : Covers 124881 128977 := checkedRange 124881 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r128977 : Covers 128977 133073 := checkedRange 128977 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r133073 : Covers 133073 137169 := checkedRange 133073 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r137169 : Covers 137169 141265 := checkedRange 137169 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r141265 : Covers 141265 145361 := checkedRange 141265 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r145361 : Covers 145361 149457 := checkedRange 145361 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r149457 : Covers 149457 153553 := checkedRange 149457 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r153553 : Covers 153553 157649 := checkedRange 153553 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r157649 : Covers 157649 161745 := checkedRange 157649 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r161745 : Covers 161745 165841 := checkedRange 161745 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r165841 : Covers 165841 169937 := checkedRange 165841 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r169937 : Covers 169937 174033 := checkedRange 169937 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r174033 : Covers 174033 178129 := checkedRange 174033 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r178129 : Covers 178129 182225 := checkedRange 178129 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r182225 : Covers 182225 186321 := checkedRange 182225 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r186321 : Covers 186321 190417 := checkedRange 186321 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r190417 : Covers 190417 194513 := checkedRange 190417 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r194513 : Covers 194513 198609 := checkedRange 194513 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r198609 : Covers 198609 202705 := checkedRange 198609 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r202705 : Covers 202705 206801 := checkedRange 202705 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r206801 : Covers 206801 210897 := checkedRange 206801 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r210897 : Covers 210897 214993 := checkedRange 210897 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r214993 : Covers 214993 219089 := checkedRange 214993 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r219089 : Covers 219089 223185 := checkedRange 219089 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r223185 : Covers 223185 227281 := checkedRange 223185 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r227281 : Covers 227281 231377 := checkedRange 227281 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r231377 : Covers 231377 235473 := checkedRange 231377 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r235473 : Covers 235473 239569 := checkedRange 235473 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r239569 : Covers 239569 243665 := checkedRange 239569 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r243665 : Covers 243665 247761 := checkedRange 243665 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r247761 : Covers 247761 251857 := checkedRange 247761 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r251857 : Covers 251857 255953 := checkedRange 251857 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r255953 : Covers 255953 260049 := checkedRange 255953 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r260049 : Covers 260049 264145 := checkedRange 260049 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r264145 : Covers 264145 268241 := checkedRange 264145 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r268241 : Covers 268241 272337 := checkedRange 268241 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r272337 : Covers 272337 276433 := checkedRange 272337 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r276433 : Covers 276433 280529 := checkedRange 276433 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r280529 : Covers 280529 284625 := checkedRange 280529 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r284625 : Covers 284625 288721 := checkedRange 284625 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r288721 : Covers 288721 292817 := checkedRange 288721 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r292817 : Covers 292817 296913 := checkedRange 292817 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r296913 : Covers 296913 301009 := checkedRange 296913 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r301009 : Covers 301009 305105 := checkedRange 301009 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r305105 : Covers 305105 309201 := checkedRange 305105 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r309201 : Covers 309201 313297 := checkedRange 309201 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r313297 : Covers 313297 317393 := checkedRange 313297 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r317393 : Covers 317393 321489 := checkedRange 317393 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r321489 : Covers 321489 325585 := checkedRange 321489 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r325585 : Covers 325585 329681 := checkedRange 325585 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r329681 : Covers 329681 333777 := checkedRange 329681 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r333777 : Covers 333777 337873 := checkedRange 333777 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r337873 : Covers 337873 341969 := checkedRange 337873 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r341969 : Covers 341969 346065 := checkedRange 341969 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r346065 : Covers 346065 350161 := checkedRange 346065 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r350161 : Covers 350161 354257 := checkedRange 350161 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r354257 : Covers 354257 358353 := checkedRange 354257 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r358353 : Covers 358353 362449 := checkedRange 358353 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r362449 : Covers 362449 366545 := checkedRange 362449 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r366545 : Covers 366545 370641 := checkedRange 366545 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r370641 : Covers 370641 374737 := checkedRange 370641 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r374737 : Covers 374737 378833 := checkedRange 374737 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r378833 : Covers 378833 382929 := checkedRange 378833 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r382929 : Covers 382929 387025 := checkedRange 382929 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r387025 : Covers 387025 391121 := checkedRange 387025 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r391121 : Covers 391121 395217 := checkedRange 391121 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r395217 : Covers 395217 399313 := checkedRange 395217 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r399313 : Covers 399313 403409 := checkedRange 399313 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r403409 : Covers 403409 407505 := checkedRange 403409 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r407505 : Covers 407505 411601 := checkedRange 407505 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r411601 : Covers 411601 415697 := checkedRange 411601 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r415697 : Covers 415697 419793 := checkedRange 415697 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r419793 : Covers 419793 423889 := checkedRange 419793 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r423889 : Covers 423889 427985 := checkedRange 423889 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r427985 : Covers 427985 432081 := checkedRange 427985 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r432081 : Covers 432081 436177 := checkedRange 432081 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r436177 : Covers 436177 440273 := checkedRange 436177 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r440273 : Covers 440273 444369 := checkedRange 440273 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r444369 : Covers 444369 448465 := checkedRange 444369 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r448465 : Covers 448465 452561 := checkedRange 448465 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r452561 : Covers 452561 456657 := checkedRange 452561 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r456657 : Covers 456657 460753 := checkedRange 456657 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r460753 : Covers 460753 464849 := checkedRange 460753 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r464849 : Covers 464849 468945 := checkedRange 464849 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r468945 : Covers 468945 473041 := checkedRange 468945 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r473041 : Covers 473041 477137 := checkedRange 473041 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r477137 : Covers 477137 481233 := checkedRange 477137 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r481233 : Covers 481233 485329 := checkedRange 481233 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r485329 : Covers 485329 489425 := checkedRange 485329 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r489425 : Covers 489425 493521 := checkedRange 489425 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r493521 : Covers 493521 497617 := checkedRange 493521 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r497617 : Covers 497617 501713 := checkedRange 497617 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r501713 : Covers 501713 505809 := checkedRange 501713 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r505809 : Covers 505809 509905 := checkedRange 505809 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r509905 : Covers 509905 514001 := checkedRange 509905 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r514001 : Covers 514001 518097 := checkedRange 514001 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r518097 : Covers 518097 522193 := checkedRange 518097 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r522193 : Covers 522193 526289 := checkedRange 522193 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r526289 : Covers 526289 530385 := checkedRange 526289 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r530385 : Covers 530385 534481 := checkedRange 530385 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r534481 : Covers 534481 538577 := checkedRange 534481 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r538577 : Covers 538577 542673 := checkedRange 538577 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r542673 : Covers 542673 546769 := checkedRange 542673 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r546769 : Covers 546769 550865 := checkedRange 546769 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r550865 : Covers 550865 554961 := checkedRange 550865 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r554961 : Covers 554961 559057 := checkedRange 554961 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r559057 : Covers 559057 563153 := checkedRange 559057 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r563153 : Covers 563153 567249 := checkedRange 563153 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r567249 : Covers 567249 571345 := checkedRange 567249 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r571345 : Covers 571345 575441 := checkedRange 571345 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r575441 : Covers 575441 579537 := checkedRange 575441 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r579537 : Covers 579537 583633 := checkedRange 579537 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r583633 : Covers 583633 587729 := checkedRange 583633 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r587729 : Covers 587729 591825 := checkedRange 587729 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r591825 : Covers 591825 595921 := checkedRange 591825 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r595921 : Covers 595921 600017 := checkedRange 595921 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r600017 : Covers 600017 604113 := checkedRange 600017 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r604113 : Covers 604113 608209 := checkedRange 604113 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r608209 : Covers 608209 612305 := checkedRange 608209 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r612305 : Covers 612305 616401 := checkedRange 612305 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r616401 : Covers 616401 620497 := checkedRange 616401 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r620497 : Covers 620497 624593 := checkedRange 620497 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r624593 : Covers 624593 628689 := checkedRange 624593 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r628689 : Covers 628689 632785 := checkedRange 628689 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r632785 : Covers 632785 636881 := checkedRange 632785 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r636881 : Covers 636881 640977 := checkedRange 636881 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r640977 : Covers 640977 645073 := checkedRange 640977 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r645073 : Covers 645073 649169 := checkedRange 645073 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r649169 : Covers 649169 653265 := checkedRange 649169 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r653265 : Covers 653265 657361 := checkedRange 653265 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r657361 : Covers 657361 661457 := checkedRange 657361 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r661457 : Covers 661457 665553 := checkedRange 661457 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r665553 : Covers 665553 669649 := checkedRange 665553 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r669649 : Covers 669649 673745 := checkedRange 669649 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r673745 : Covers 673745 677841 := checkedRange 673745 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r677841 : Covers 677841 681937 := checkedRange 677841 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r681937 : Covers 681937 686033 := checkedRange 681937 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r686033 : Covers 686033 690129 := checkedRange 686033 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r690129 : Covers 690129 694225 := checkedRange 690129 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r694225 : Covers 694225 698321 := checkedRange 694225 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r698321 : Covers 698321 702417 := checkedRange 698321 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r702417 : Covers 702417 706513 := checkedRange 702417 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r706513 : Covers 706513 710609 := checkedRange 706513 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r710609 : Covers 710609 714705 := checkedRange 710609 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r714705 : Covers 714705 718801 := checkedRange 714705 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r718801 : Covers 718801 722897 := checkedRange 718801 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r722897 : Covers 722897 726993 := checkedRange 722897 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r726993 : Covers 726993 731089 := checkedRange 726993 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r731089 : Covers 731089 735185 := checkedRange 731089 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r735185 : Covers 735185 739281 := checkedRange 735185 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r739281 : Covers 739281 743377 := checkedRange 739281 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r743377 : Covers 743377 747473 := checkedRange 743377 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r747473 : Covers 747473 751569 := checkedRange 747473 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r751569 : Covers 751569 755665 := checkedRange 751569 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r755665 : Covers 755665 759761 := checkedRange 755665 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r759761 : Covers 759761 763857 := checkedRange 759761 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r763857 : Covers 763857 767953 := checkedRange 763857 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r767953 : Covers 767953 772049 := checkedRange 767953 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r772049 : Covers 772049 776145 := checkedRange 772049 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r776145 : Covers 776145 780241 := checkedRange 776145 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r780241 : Covers 780241 784337 := checkedRange 780241 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r784337 : Covers 784337 788433 := checkedRange 784337 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r788433 : Covers 788433 792529 := checkedRange 788433 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r792529 : Covers 792529 796625 := checkedRange 792529 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r796625 : Covers 796625 800721 := checkedRange 796625 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r800721 : Covers 800721 804817 := checkedRange 800721 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r804817 : Covers 804817 808913 := checkedRange 804817 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r808913 : Covers 808913 813009 := checkedRange 808913 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r813009 : Covers 813009 817105 := checkedRange 813009 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r817105 : Covers 817105 821201 := checkedRange 817105 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r821201 : Covers 821201 825297 := checkedRange 821201 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r825297 : Covers 825297 829393 := checkedRange 825297 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r829393 : Covers 829393 833489 := checkedRange 829393 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r833489 : Covers 833489 837585 := checkedRange 833489 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r837585 : Covers 837585 841681 := checkedRange 837585 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r841681 : Covers 841681 845777 := checkedRange 841681 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r845777 : Covers 845777 849873 := checkedRange 845777 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r849873 : Covers 849873 853969 := checkedRange 849873 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r853969 : Covers 853969 858065 := checkedRange 853969 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r858065 : Covers 858065 862161 := checkedRange 858065 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r862161 : Covers 862161 866257 := checkedRange 862161 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r866257 : Covers 866257 870353 := checkedRange 866257 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r870353 : Covers 870353 874449 := checkedRange 870353 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r874449 : Covers 874449 878545 := checkedRange 874449 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r878545 : Covers 878545 882641 := checkedRange 878545 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r882641 : Covers 882641 886737 := checkedRange 882641 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r886737 : Covers 886737 890833 := checkedRange 886737 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r890833 : Covers 890833 894929 := checkedRange 890833 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r894929 : Covers 894929 899025 := checkedRange 894929 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r899025 : Covers 899025 903121 := checkedRange 899025 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r903121 : Covers 903121 907217 := checkedRange 903121 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r907217 : Covers 907217 911313 := checkedRange 907217 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r911313 : Covers 911313 915409 := checkedRange 911313 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r915409 : Covers 915409 919505 := checkedRange 915409 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r919505 : Covers 919505 923601 := checkedRange 919505 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r923601 : Covers 923601 927697 := checkedRange 923601 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r927697 : Covers 927697 931793 := checkedRange 927697 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r931793 : Covers 931793 935889 := checkedRange 931793 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r935889 : Covers 935889 939985 := checkedRange 935889 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r939985 : Covers 939985 944081 := checkedRange 939985 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r944081 : Covers 944081 948177 := checkedRange 944081 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r948177 : Covers 948177 952273 := checkedRange 948177 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r952273 : Covers 952273 956369 := checkedRange 952273 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r956369 : Covers 956369 960465 := checkedRange 956369 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r960465 : Covers 960465 964561 := checkedRange 960465 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r964561 : Covers 964561 968657 := checkedRange 964561 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r968657 : Covers 968657 972753 := checkedRange 968657 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r972753 : Covers 972753 976849 := checkedRange 972753 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r976849 : Covers 976849 980945 := checkedRange 976849 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r980945 : Covers 980945 985041 := checkedRange 980945 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r985041 : Covers 985041 989137 := checkedRange 985041 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r989137 : Covers 989137 993233 := checkedRange 989137 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r993233 : Covers 993233 997329 := checkedRange 993233 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem r995905 : Covers 995905 1000001 := checkedRange 995905 (by decide +kernel)

private theorem covered : Covers 2001 1000001 :=
  (join (by decide)
    (join (by decide)
      (join (by decide)
        (join (by decide)
          (join (by decide)
            (join (by decide)
              (join (by decide) r2001 (join (by decide) r6097 r10193))
              (join (by decide) (join (by decide) r14289 r18385) (join (by decide) r22481 r26577)))
            (join (by decide)
              (join (by decide) (join (by decide) r30673 r34769) (join (by decide) r38865 r42961))
              (join (by decide) (join (by decide) r47057 r51153) (join (by decide) r55249 r59345))))
          (join (by decide)
            (join (by decide)
              (join (by decide) r63441 (join (by decide) r67537 r71633))
              (join (by decide) (join (by decide) r75729 r79825) (join (by decide) r83921 r88017)))
            (join (by decide)
              (join (by decide) (join (by decide) r92113 r96209) (join (by decide) r100305 r104401))
              (join (by decide) (join (by decide) r108497 r112593) (join (by decide) r116689 r120785)))))
        (join (by decide)
          (join (by decide)
            (join (by decide)
              (join (by decide) r124881 (join (by decide) r128977 r133073))
              (join (by decide) (join (by decide) r137169 r141265) (join (by decide) r145361 r149457)))
            (join (by decide)
              (join (by decide) (join (by decide) r153553 r157649) (join (by decide) r161745 r165841))
              (join (by decide) (join (by decide) r169937 r174033) (join (by decide) r178129 r182225))))
          (join (by decide)
            (join (by decide)
              (join (by decide) (join (by decide) r186321 r190417) (join (by decide) r194513 r198609))
              (join (by decide) (join (by decide) r202705 r206801) (join (by decide) r210897 r214993)))
            (join (by decide)
              (join (by decide) (join (by decide) r219089 r223185) (join (by decide) r227281 r231377))
              (join (by decide) (join (by decide) r235473 r239569) (join (by decide) r243665 r247761))))))
      (join (by decide)
        (join (by decide)
          (join (by decide)
            (join (by decide)
              (join (by decide) r251857 (join (by decide) r255953 r260049))
              (join (by decide) (join (by decide) r264145 r268241) (join (by decide) r272337 r276433)))
            (join (by decide)
              (join (by decide) (join (by decide) r280529 r284625) (join (by decide) r288721 r292817))
              (join (by decide) (join (by decide) r296913 r301009) (join (by decide) r305105 r309201))))
          (join (by decide)
            (join (by decide)
              (join (by decide) r313297 (join (by decide) r317393 r321489))
              (join (by decide) (join (by decide) r325585 r329681) (join (by decide) r333777 r337873)))
            (join (by decide)
              (join (by decide) (join (by decide) r341969 r346065) (join (by decide) r350161 r354257))
              (join (by decide) (join (by decide) r358353 r362449) (join (by decide) r366545 r370641)))))
        (join (by decide)
          (join (by decide)
            (join (by decide)
              (join (by decide) r374737 (join (by decide) r378833 r382929))
              (join (by decide) (join (by decide) r387025 r391121) (join (by decide) r395217 r399313)))
            (join (by decide)
              (join (by decide) (join (by decide) r403409 r407505) (join (by decide) r411601 r415697))
              (join (by decide) (join (by decide) r419793 r423889) (join (by decide) r427985 r432081))))
          (join (by decide)
            (join (by decide)
              (join (by decide) (join (by decide) r436177 r440273) (join (by decide) r444369 r448465))
              (join (by decide) (join (by decide) r452561 r456657) (join (by decide) r460753 r464849)))
            (join (by decide)
              (join (by decide) (join (by decide) r468945 r473041) (join (by decide) r477137 r481233))
              (join (by decide) (join (by decide) r485329 r489425) (join (by decide) r493521 r497617)))))))
    (join (by decide)
      (join (by decide)
        (join (by decide)
          (join (by decide)
            (join (by decide)
              (join (by decide) r501713 (join (by decide) r505809 r509905))
              (join (by decide) (join (by decide) r514001 r518097) (join (by decide) r522193 r526289)))
            (join (by decide)
              (join (by decide) (join (by decide) r530385 r534481) (join (by decide) r538577 r542673))
              (join (by decide) (join (by decide) r546769 r550865) (join (by decide) r554961 r559057))))
          (join (by decide)
            (join (by decide)
              (join (by decide) r563153 (join (by decide) r567249 r571345))
              (join (by decide) (join (by decide) r575441 r579537) (join (by decide) r583633 r587729)))
            (join (by decide)
              (join (by decide) (join (by decide) r591825 r595921) (join (by decide) r600017 r604113))
              (join (by decide) (join (by decide) r608209 r612305) (join (by decide) r616401 r620497)))))
        (join (by decide)
          (join (by decide)
            (join (by decide)
              (join (by decide) r624593 (join (by decide) r628689 r632785))
              (join (by decide) (join (by decide) r636881 r640977) (join (by decide) r645073 r649169)))
            (join (by decide)
              (join (by decide) (join (by decide) r653265 r657361) (join (by decide) r661457 r665553))
              (join (by decide) (join (by decide) r669649 r673745) (join (by decide) r677841 r681937))))
          (join (by decide)
            (join (by decide)
              (join (by decide) (join (by decide) r686033 r690129) (join (by decide) r694225 r698321))
              (join (by decide) (join (by decide) r702417 r706513) (join (by decide) r710609 r714705)))
            (join (by decide)
              (join (by decide) (join (by decide) r718801 r722897) (join (by decide) r726993 r731089))
              (join (by decide) (join (by decide) r735185 r739281) (join (by decide) r743377 r747473))))))
      (join (by decide)
        (join (by decide)
          (join (by decide)
            (join (by decide)
              (join (by decide) r751569 (join (by decide) r755665 r759761))
              (join (by decide) (join (by decide) r763857 r767953) (join (by decide) r772049 r776145)))
            (join (by decide)
              (join (by decide) (join (by decide) r780241 r784337) (join (by decide) r788433 r792529))
              (join (by decide) (join (by decide) r796625 r800721) (join (by decide) r804817 r808913))))
          (join (by decide)
            (join (by decide)
              (join (by decide) r813009 (join (by decide) r817105 r821201))
              (join (by decide) (join (by decide) r825297 r829393) (join (by decide) r833489 r837585)))
            (join (by decide)
              (join (by decide) (join (by decide) r841681 r845777) (join (by decide) r849873 r853969))
              (join (by decide) (join (by decide) r858065 r862161) (join (by decide) r866257 r870353)))))
        (join (by decide)
          (join (by decide)
            (join (by decide)
              (join (by decide) r874449 (join (by decide) r878545 r882641))
              (join (by decide) (join (by decide) r886737 r890833) (join (by decide) r894929 r899025)))
            (join (by decide)
              (join (by decide) (join (by decide) r903121 r907217) (join (by decide) r911313 r915409))
              (join (by decide) (join (by decide) r919505 r923601) (join (by decide) r927697 r931793))))
          (join (by decide)
            (join (by decide)
              (join (by decide) (join (by decide) r935889 r939985) (join (by decide) r944081 r948177))
              (join (by decide) (join (by decide) r952273 r956369) (join (by decide) r960465 r964561)))
            (join (by decide)
              (join (by decide) (join (by decide) r968657 r972753) (join (by decide) r976849 r980945))
              (join (by decide) (join (by decide) r985041 r989137) (join (by decide) r993233 r995905))))))))

end A219842Window

theorem OMA.solution : OMA.R_oeis_a219842_R1_H1_R2.H1 := by
  intro n _ lo hi
  exact A219842Window.search_sound lo hi 148 1 (by decide) (by decide)
    (A219842Window.covered n lo (Nat.lt_succ_of_le hi))
