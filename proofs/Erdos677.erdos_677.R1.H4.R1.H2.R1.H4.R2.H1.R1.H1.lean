/-
Erdős Problem #677 — Zero-Subgoal Leaf Closing High-m Quadratic Strip up to 2^28
Author: Ethan Cheung (@Ethan-prog-netizen)
-/
import OMAReductions.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H4_R2_H1_R1
import Mathlib


-- Credit: Ethan Cheung (@Ethan-prog-netizen)
-- Target pin: FormalConjectures commit 9097e2f90e66d2f6244209cb1c07f7120d17ec53, Lean 4.33.1

/-!
Erdos Problem 677: High-m Finite Quadratic Strip Extension across [2^26, 2^28]

Pure-kernel Lean 4.33.1 formalization extending the quadratic strip closure
`324 * k ≤ m ≤ 4 * k ^ 2` across `[67108864, 268435456]` (`[2^26, 2^28]`),
closing the entire quadratic strip `324 * k ≤ m ≤ 4 * k ^ 2` for ALL `81 ≤ k ≤ 8192`.

Architecture:
1. Single primorial-GCD primality certifier up to `16411 ^ 2 = 269320921 > 2 ^ 28`:
   uses `primorial131` (product of all 31 primes `< 131`, `131 ^ 2 = 17161 > 16411`)
   and `primorial16411` (product of all 1900 primes `< 16411`), verified in 64 chunks
   via pure-kernel `decide` and combined via a balanced term-mode merge tree.
2. Even-offset-packed prime-gap delta ladder (`≤ 80` deltas per pure-kernel chunk):
   - Full contiguous band `[26243, 268437431)` covering `[26244, 268435456]`:
     65355 prime witnesses (32860 in `[2^26, 2^28]`) in 817 chunks.
3. Public theorems:
   - `erdos677_close_quadratic_strip_67108864_to_268435456`
   - `erdos677_close_quadratic_strip_up_to_268435456`
   - `erdos677_close_full_quadratic_strip_k_le_8192`
-/

namespace Erdos677HighMFiniteBand2pow26To2pow28

open Finset Nat

-- =============================================================================
-- SECTION 1: SINGLE PRIMORIAL-GCD PRIMALITY CERTIFIER UP TO 16411^2 = 269320921
-- =============================================================================

private def primorial131 : ℕ := 4014476939333036189094441199026045136645885247730

private def primorial16411 : ℕ := 0x8c8adb36af6569a95372224afa6da5e9f7501a21daf44994283fd93c9928ff0472b37b16bd0f2938b4c7a7074b686bb867da86dc734fd61429733b6502c3789c29a37c433893c067b34c9cebb7cbf10e1d522c8c6743ab6b89b086d703cd88b3ae7627078e12a50f457af020bf21024dc42651e6116efcd649c122ec536dbbaff3289118d8c5a30d4e689a12e829b711ec7571e4702a79d15e52ea9cabe7cb7ad77f016d16db34bb559c53a1a6fe088c18a0d2b252a40f70a1a891f54e9c078d4447cf31b1aec3e49b95db90047e3b6ddd1d5b8f672e72c6cdbca823b35267959a71c0ee8774347c2892d6b4052f05ad3d4f7ccb469f114e4182da9eff9e61a9ebec0cf963430ebdd89296e941a547eda6ef7b814d202d4f5cf61d4d1c0f4b67cb9d13b53148151848762f3b5ca0a067c3e93a5a5b33b3808b19c61e81d571b79deeaa6245ac6fb91299b7b73705cfa16580b4ee9dc6fe1a158b662e6679050a5fb25752872516aff93f840e95d2f1a68b8d499ecef4521d7069b6a2ef0c45fa8f2cfbeaf2beec4a0b0787ea11b529adfdc3828124aac248571edd2f337b6918bfd2bdd3ed24897bcd1970b13ae244d644bdb9a06c7f800cef01aed1393aa63b93477593f54226e80a824104dc5ac72440be06ea0e2bb67fdca846f83410d2ec825f660d813e733c1cc68ea0d0865d4cad4e38c99897f54ed628e6f801624549ec72b171eabf9af5b9b227a2dcc73bfdabbf48147bfaed86fdcceb94a5c8abd392fc04dca04dc799bd5276616c36e3626abfa8ced9a685dc65dd231eab0e57f5a60ee2fc46bb0a3cd2b5ff170de6c80e91854cf8e1a2c79f2395965c33a1e23996d9a91fb8dc5f838f099e8c0327d45f08670c28b9e520b32c15a81dc62a245ded473078720a6a9a595c76a40ab87ca792a09f2c4f564267708bfde96fa7acc97744010619736afd70a44158cbac991ad0364ebb3887d5a72a2b0e3c0fa2df5d4f0249dff1379a482a66899ff8c73cc33d195a2b2916f1941df16cb2d5d57cc4a27646012656b6b5c1e096d919118df5a0adca81b6c08d570da1f8c23a110c4e12765b8b037ee785347452636cbb93ebcf5c650e551a559615b40a791040aeec4a695117dc1c4e2b426e60d1be5494aba0f9bcaeaa1a324891f07b2d23bf64dcacb23d329e2f3c5166ef502d4289284b2f4b13afd7eb97849d26250adaf96e6b850c315bf9a7df0fb8765ccc8a05d198a6e510c47fd515d1b2e98a52cd40b1ea231cd9e34218f3bc3b4c2d8cdcf3ae60c2cbebb8a50d7f41c2fe5f9269ca4b967d38aba99f7972948d3d8bf801af18224dd4d6af8645eea822523ed4e50126e62048cbd4f029ed89a058d0a937e761cb9d9d8633a35f6a87fc85653ddaf880a6a29a4ca100f2891b5162c5c7fd45fef2393997fb9a3c2d3f1d46f599a376a6a3676af79387ef4a6d8cd7d6171785eb8d42291531afcc0942899fdaa9ca8b70fb960c7967fc7537a3cffb2b426e0f3fc9b0eb4694a5ff6365a481c6133c0acb3c20e262cfcd3e0707b0407f5266d09bb2626190c28db2ccffa0254f6a21c16d9efae081bf0d9b9e70a4b78fc226e8f6805db9466ac4fb8747d4eaabbeb1a4dfd9b2f8d8fc4b733807bbd4054fbdff024780a7a1de8b476dd165250286a22d2563f6d786957489807f5200a4e4493f239555bf93ca515d5f183ff08c5c12eda23f9887a655a312bed9d3ad969add6fdb8e34e4bed5d1567b44f45a0057307021aabbef3929cf8996576f0029785dda3718cb7481e897f348fa4efc445de15533c3502104eda177c96da11748422ba332502f7d5dffcb944f53be3623c87e8d6131d8922161220d4af7dcb59236ad663e7a85d6dd49390f7b702233f9be052f7e659d9fae62dc1041744681d2fd4671abb7666b03641cd8367f9c514c58eaefd5410198d89a31773f8b45a710f99008a7c595195b518cec9ff3ee02e91e493069c6e91c8f73ca350e3ef3a4f7f4bc854b370b0c6293ba0c8777e6b4c55afb46c82ef1bf0174bc99b16a8e91fb663f8feb31209ea35a2f3c36ab972ed4e11c4fd3a3a43333a86f4f4bb10576d1f14ff81f4d3d22063e4c4313893f487d404518e04fe771ba18f10597ee160e1a4dc8ad0ea329ab5cfa3d2ba1a06b413c6de8fcdc182b2452e3ac895afef18c62d3e4b4d2c134500515990def467cf31d6a47d86e22dd9aed7a6ab778618cf70a9673e159442002933d0cfb0d77b8105a7a24ac83db9cfc5dc2826bd7c4c22395180c289d65badb31a6d690ade53bae43de95b6ed9302e7cc0382d145dbdc764d3beadb48a31b9040f5a53629bad66ec5b116f3277c95f667ccc8ac8b49373cdffdec8256d62fa392f39cd863aa39582f9ef082054f8b7115c5fa772f4322e371b1d82c4f086ed1b1d879c56762bf361cbfb2cf30fcad2f6a1b3825011d7019cd3e238706f50e5fe77103c5e7175e5d99736e26cf63bf7e29740d9089ef78c90cb60f882fb9a1e417a16de56f3a5d2395e83bd658708a4d0299814070a2961bbade9138a1fc4936f74adad188dc24cb28e57e6009149987301bd4bb49b9ceeb633891e93a17a8b185f454ac197c38cb12429c5a38d2280fae3bf39d80353247d94046a1fcb64873843d7a57dcdac1caae98ba0c5123dac69c942792b73b85472822680a51aaeac2b9542ef0a51f5e93c8ec4a0e967f32c8a0c5e350446b127ce528d6538f567a689d6cb8a14a528c21af79ccc0aa0b7606dfb768f46ddfe5f9581b578b4a26ea15008e633175ae2bfb98ace643a9d60064b808949861482b147a3adc400fb3acbe59d65314e8b0391f747c70a3d220cb046ce4ca60c41f4e9f0a63d5bea3181ef83cbab20b74f1a7cfe7dce0e57f2e930a53c2599cf10686711aa29c59cfb8dcf3c2bfbc7c2809a6e5ca277902bcc1d1defff69875199411e42e808e8cb3563791022962ae7dc0ba55f7d9a025b1fb6f4833129c2356ac954edb3b8b161b514b79af81a4867e2ae25c7fff1bae251b41c1386f1506e9902c30e938b7578444726f20998c01dcdf64c4d61bb4046a51522e82a283298da25f010f36b162750ea6ff241c8bc4fd49dc8aefe21f556cd4c8e20c57ba044135e4e2599c2aea0306161962f07eb1fec12819940c4cddb6b4a56cf891c75198f94a2392d2cd04edb49280c32a25ff21b70401f93bed118e9107b7acdf4a3e51d78cb5deb321d14aaef369232b4c92b917c1a39f1a31b8d6abe215bb793cfdb2dd5c696290b6dde0332cf5fcdf5a28570481329c77fa35047393544d290dc16ed5f6132aaef70b4e6035b7966aa0456897ca756d421c9776d08ed3b296fcf98b711aa4790ec9ce5d412217386f09cb27819ba4f45864b0857d3c0bbd4e022a65ccff7d0777a619a082375f1d243b831d13c433f6ffff4448728ecc81b0951e9d966edc4dd6bb0c546dba09258b3558cc25147ae8270ed39a365845174afe674acb687be74f28478ce1a956f34f0acc02a43be894f98287b782fe5e3a0203cd9b9523b9a29cffbbd9c5317543cba6333543f9315765b78f3f9c4914d46795b2d6bf9e523d70cc4036fef44d7cd82668b8b2b3bf1a93eeb7d866745f95767fe38f14e8fdcaad7657cfbf40718e6946f2384b8b3fb89f02cc5247e4604dc01a0694366605af6f493ef83d1841590908a3168c8a359732f4e8c3ca7dbc07344a234f93888c13781516853bc26859bde283e7ba8a0bdab01a8f75329a6fb43331a26cb127c54db43d22dfad4e0c5a2872e625e8ceefe4069422964194a4e11c339763abb1718f4571682ff140624686978f61b4620dac0ce274069bd2d8d05cd88fa455166cf4183ca988f8bbb1f76fc45e296d95ab4184ee17df540ec720f8e6d95cdacfadeddd1a8a284a2a5a3498332839f9058da07f9a481c1a920398b06d76ce432d760af696a4a1b07b70dca2e31cad5a3ffd83ab5b6db2766927617df5c8ffb90f6e145256e85e76a3f62d06e2c862f9678084a6afbd061519f77267a7367abc67c3392aca512497e68a307844faf07879902f95e10984c64aa741561742aa4620d99676380a1f5dc7a0386af6a2bdc767b8085762da40a334c35e4ecfb78b7d931159ddae4462e44d293f2

private def fastPrime16411 (p : ℕ) : Bool :=
  decide (16411 ≤ p) && decide (p < 269320921) && (Nat.gcd p primorial16411 == 1)

private lemma minFac_mul_self_le {p : ℕ} (hp2 : 2 ≤ p) (hnp : ¬ p.Prime) :
    p.minFac * p.minFac ≤ p := by
  set q := p.minFac
  have hq_prime : q.Prime := Nat.minFac_prime (by omega)
  have hq_dvd : q ∣ p := Nat.minFac_dvd p
  have hmul : p / q * q = p := Nat.div_mul_cancel hq_dvd
  have hdiv2 : 2 ≤ p / q := by
    have h1 : 1 ≤ p / q := Nat.div_pos (Nat.le_of_dvd (by omega) hq_dvd) hq_prime.pos
    have hne1 : 1 ≠ p / q := by
      intro h
      rw [← h, one_mul] at hmul
      exact hnp (hmul ▸ hq_prime)
    exact Nat.succ_le_of_lt (Nat.lt_of_le_of_ne h1 hne1)
  have hdiv_dvd : p / q ∣ p := ⟨q, hmul.symm⟩
  have hq_le : q ≤ p / q := Nat.minFac_le_of_dvd hdiv2 hdiv_dvd
  have hsq : q * q ≤ p / q * q := Nat.mul_le_mul_right q hq_le
  simpa [hmul] using hsq

private lemma prime_dvd_list_prod {q : ℕ} (hq : q.Prime) :
    ∀ L : List ℕ, q ∣ L.prod → ∃ d ∈ L, q ∣ d := by
  intro L
  induction L with
  | nil =>
      intro h
      simp only [List.prod_nil] at h
      exact absurd h hq.not_dvd_one
  | cons a t ih =>
      intro h
      simp only [List.prod_cons] at h
      rcases hq.dvd_mul.mp h with ha | ht
      · exact ⟨a, by simp, ha⟩
      · obtain ⟨d, hd, hqd⟩ := ih ht
        exact ⟨d, by simp [hd], hqd⟩

private lemma primorial131_eq_prod :
    primorial131 = ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127] : List ℕ).prod := by
  decide

private lemma gcd_primorial131_eq_one {q : ℕ} (hq : q.Prime) (hge : 131 ≤ q) :
    Nat.gcd q primorial131 = 1 := by
  rcases hq.eq_one_or_self_of_dvd (Nat.gcd q primorial131) (Nat.gcd_dvd_left q primorial131) with h1 | hqeq
  · exact h1
  · have hdvd : q ∣ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127] : List ℕ).prod := by
      rw [← primorial131_eq_prod, ← hqeq]
      exact Nat.gcd_dvd_right q primorial131
    obtain ⟨d, hd_mem, hqd⟩ := prime_dvd_list_prod hq _ hdvd
    have hd_bounds : 0 < d ∧ d < 131 :=
      (by decide : ∀ x ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127] : List ℕ), 0 < x ∧ x < 131) d hd_mem
    have hq_le : q ≤ d := Nat.le_of_dvd hd_bounds.1 hqd
    omega

private lemma prime_lt_131_dvd_primorial {q : ℕ} (hq : q.Prime) (hlt : q < 131) :
    q ∣ primorial16411 := by
  have hok : ∀ j : Fin 131,
      (2 ≤ j.1 ∧ (j.1 ∈ ([2, 3, 5, 7, 11] : List ℕ) ∨ ∀ d ∈ ([2, 3, 5, 7, 11] : List ℕ), j.1 % d ≠ 0)) →
      primorial16411 % j.1 = 0 := by
    decide
  have hcond : 2 ≤ q ∧ (q ∈ ([2, 3, 5, 7, 11] : List ℕ) ∨ ∀ d ∈ ([2, 3, 5, 7, 11] : List ℕ), q % d ≠ 0) := by
    refine ⟨hq.two_le, ?_⟩
    by_cases h11 : q ≤ 11
    · left
      have h2 : 2 ≤ q := hq.two_le
      have h4 : q ≠ 4 := fun h => absurd (h ▸ hq) (by decide +kernel)
      have h6 : q ≠ 6 := fun h => absurd (h ▸ hq) (by decide +kernel)
      have h8 : q ≠ 8 := fun h => absurd (h ▸ hq) (by decide +kernel)
      have h9 : q ≠ 9 := fun h => absurd (h ▸ hq) (by decide +kernel)
      have h10 : q ≠ 10 := fun h => absurd (h ▸ hq) (by decide +kernel)
      rcases (by omega : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 11) with rfl | rfl | rfl | rfl | rfl <;> decide
    · right
      intro d hd h0
      have hdvd : d ∣ q := Nat.dvd_of_mod_eq_zero h0
      have hd_bounds : 2 ≤ d ∧ d ≤ 11 :=
        (by decide : ∀ x ∈ ([2, 3, 5, 7, 11] : List ℕ), 2 ≤ x ∧ x ≤ 11) d hd
      rcases hq.eq_one_or_self_of_dvd d hdvd with h1 | hself <;> omega
  exact Nat.dvd_of_mod_eq_zero (hok ⟨q, hlt⟩ hcond)

private abbrev PD (a b : ℕ) : Prop :=
  ∀ {q : ℕ}, a ≤ q → q < b → Nat.gcd q primorial131 = 1 → q ∣ primorial16411

private lemma pchunk (a w : ℕ)
    (h : ∀ j : Fin w, Nat.gcd (a + j.1) primorial131 = 1 → primorial16411 % (a + j.1) = 0) :
    PD a (a + w) := by
  intro q ha hb hgcd
  have hqeq : a + (q - a) = q := by omega
  have hres := h ⟨q - a, by omega⟩
  dsimp only at hres
  rw [hqeq] at hres
  exact Nat.dvd_of_mod_eq_zero (hres hgcd)

private lemma pm {a b c : ℕ} (h1 : PD a b) (h2 : PD b c) : PD a c := by
  intro q ha hc hgcd
  by_cases hb : q < b
  · exact h1 ha hb hgcd
  · exact h2 (by omega) hc hgcd

private lemma pm8 {a b c d e f g h i : ℕ}
    (h1 : PD a b) (h2 : PD b c) (h3 : PD c d) (h4 : PD d e)
    (h5 : PD e f) (h6 : PD f g) (h7 : PD g h) (h8 : PD h i) : PD a i :=
  pm (pm (pm h1 h2) (pm h3 h4)) (pm (pm h5 h6) (pm h7 h8))

set_option maxRecDepth 4096 in
private lemma s1 : PD 131 387 := pchunk 131 256 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s2 : PD 387 643 := pchunk 387 256 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s3 : PD 643 899 := pchunk 643 256 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s4 : PD 899 1155 := pchunk 899 256 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s5 : PD 1155 1411 := pchunk 1155 256 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s6 : PD 1411 1667 := pchunk 1411 256 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s7 : PD 1667 1923 := pchunk 1667 256 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s8 : PD 1923 2179 := pchunk 1923 256 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s9 : PD 2179 2435 := pchunk 2179 256 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s10 : PD 2435 2691 := pchunk 2435 256 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s11 : PD 2691 2947 := pchunk 2691 256 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s12 : PD 2947 3203 := pchunk 2947 256 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s13 : PD 3203 3459 := pchunk 3203 256 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s14 : PD 3459 3715 := pchunk 3459 256 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s15 : PD 3715 3971 := pchunk 3715 256 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s16 : PD 3971 4227 := pchunk 3971 256 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s17 : PD 4227 4483 := pchunk 4227 256 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s18 : PD 4483 4739 := pchunk 4483 256 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s19 : PD 4739 4995 := pchunk 4739 256 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s20 : PD 4995 5251 := pchunk 4995 256 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s21 : PD 5251 5507 := pchunk 5251 256 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s22 : PD 5507 5763 := pchunk 5507 256 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s23 : PD 5763 6019 := pchunk 5763 256 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s24 : PD 6019 6275 := pchunk 6019 256 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s25 : PD 6275 6531 := pchunk 6275 256 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s26 : PD 6531 6787 := pchunk 6531 256 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s27 : PD 6787 7043 := pchunk 6787 256 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s28 : PD 7043 7299 := pchunk 7043 256 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s29 : PD 7299 7555 := pchunk 7299 256 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s30 : PD 7555 7811 := pchunk 7555 256 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s31 : PD 7811 8067 := pchunk 7811 256 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s32 : PD 8067 8323 := pchunk 8067 256 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s33 : PD 8323 8579 := pchunk 8323 256 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s34 : PD 8579 8835 := pchunk 8579 256 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s35 : PD 8835 9091 := pchunk 8835 256 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s36 : PD 9091 9347 := pchunk 9091 256 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s37 : PD 9347 9603 := pchunk 9347 256 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s38 : PD 9603 9859 := pchunk 9603 256 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s39 : PD 9859 10115 := pchunk 9859 256 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s40 : PD 10115 10371 := pchunk 10115 256 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s41 : PD 10371 10627 := pchunk 10371 256 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s42 : PD 10627 10883 := pchunk 10627 256 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s43 : PD 10883 11139 := pchunk 10883 256 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s44 : PD 11139 11395 := pchunk 11139 256 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s45 : PD 11395 11651 := pchunk 11395 256 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s46 : PD 11651 11907 := pchunk 11651 256 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s47 : PD 11907 12163 := pchunk 11907 256 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s48 : PD 12163 12419 := pchunk 12163 256 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s49 : PD 12419 12675 := pchunk 12419 256 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s50 : PD 12675 12931 := pchunk 12675 256 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s51 : PD 12931 13187 := pchunk 12931 256 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s52 : PD 13187 13443 := pchunk 13187 256 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s53 : PD 13443 13699 := pchunk 13443 256 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s54 : PD 13699 13955 := pchunk 13699 256 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s55 : PD 13955 14211 := pchunk 13955 256 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s56 : PD 14211 14467 := pchunk 14211 256 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s57 : PD 14467 14723 := pchunk 14467 256 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s58 : PD 14723 14979 := pchunk 14723 256 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s59 : PD 14979 15235 := pchunk 14979 256 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s60 : PD 15235 15491 := pchunk 15235 256 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s61 : PD 15491 15747 := pchunk 15491 256 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s62 : PD 15747 16003 := pchunk 15747 256 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s63 : PD 16003 16259 := pchunk 16003 256 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s64 : PD 16259 16411 := pchunk 16259 152 (by decide +kernel)

private lemma all_sp_131_to_16411 : PD 131 16411 :=
  pm8 (pm8 s1 s2 s3 s4 s5 s6 s7 s8) (pm8 s9 s10 s11 s12 s13 s14 s15 s16) (pm8 s17 s18 s19 s20 s21
    s22 s23 s24) (pm8 s25 s26 s27 s28 s29 s30 s31 s32) (pm8 s33 s34 s35 s36 s37 s38 s39 s40) (pm8
    s41 s42 s43 s44 s45 s46 s47 s48) (pm8 s49 s50 s51 s52 s53 s54 s55 s56) (pm8 s57 s58 s59 s60 s61
    s62 s63 s64)

private lemma prime_lt_16411_dvd_primorial {q : ℕ} (hq : q.Prime) (hlt : q < 16411) :
    q ∣ primorial16411 := by
  by_cases h131 : q < 131
  · exact prime_lt_131_dvd_primorial hq h131
  · exact all_sp_131_to_16411 (by omega) hlt (gcd_primorial131_eq_one hq (by omega))

private lemma fast_prime_ge_16411_sound {p : ℕ} (hp : fastPrime16411 p = true) : p.Prime := by
  unfold fastPrime16411 at hp
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hp
  rcases hp with ⟨⟨hge, hlt⟩, hg⟩
  have hp2 : 2 ≤ p := by omega
  by_contra hnp
  have hsq := minFac_mul_self_le hp2 hnp
  have hq_prime : p.minFac.Prime := Nat.minFac_prime (by omega)
  have hq_dvd : p.minFac ∣ p := Nat.minFac_dvd p
  have hq_lt : p.minFac < 16411 := by nlinarith
  have hdvdP := prime_lt_16411_dvd_primorial hq_prime hq_lt
  exact hq_prime.not_dvd_one (hg ▸ Nat.dvd_gcd hq_dvd hdvdP)

-- =============================================================================
-- SECTION 2: EVEN-OFFSET-PACKED DELTA-LADDER ENGINE AND BLOCK-LCM CLOSURE
-- =============================================================================

private lemma bool_and_mp {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  simpa [Bool.and_eq_true] using h

private def deltaStep (a d : ℕ) : Bool :=
  fastPrime16411 (a + d) && decide (0 < d) && decide (4 * (d - 1) ^ 2 < a)

private def checkPacked (base d0 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | count + 1, lo, code =>
      deltaStep lo (d0 + 2 * (code % base)) &&
        checkPacked base d0 count (lo + (d0 + 2 * (code % base))) (code / base)

private def endPacked (base d0 : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | count + 1, lo, code =>
      endPacked base d0 count (lo + (d0 + 2 * (code % base))) (code / base)

private lemma packed_ladder_sound (base d0 : ℕ) :
    ∀ (count lo code : ℕ),
      checkPacked base d0 count lo code = true →
      ∀ m, lo ≤ m → m < endPacked base d0 count lo code →
      ∃ x d, deltaStep x d = true ∧ x ≤ m ∧ m < x + d := by
  intro count
  induction count with
  | zero =>
      intro lo code _ m h1 h2
      simp only [endPacked] at h2
      omega
  | succ c ih =>
      intro lo code hchk m hlo hhi
      simp only [checkPacked] at hchk
      simp only [endPacked] at hhi
      have ⟨hstep, hrest⟩ := bool_and_mp hchk
      rcases lt_or_ge m (lo + (d0 + 2 * (code % base))) with hlt | hge
      · exact ⟨lo, d0 + 2 * (code % base), hstep, hlo, hlt⟩
      · exact ih (lo + (d0 + 2 * (code % base))) (code / base) hrest m hge hhi

private lemma prime_dvd_lcm_iff {p a b : ℕ} (hp : p.Prime) :
    p ∣ Nat.lcm a b ↔ p ∣ a ∨ p ∣ b := by
  constructor
  · intro h
    have hmul : p ∣ a * b := dvd_trans h (Nat.lcm_dvd (dvd_mul_right a b) (dvd_mul_left b a))
    exact hp.dvd_mul.mp hmul
  · intro h
    rcases h with ha | hb
    · exact dvd_trans ha (Nat.dvd_lcm_left a b)
    · exact dvd_trans hb (Nat.dvd_lcm_right a b)

private lemma prime_dvd_finset_lcm_iff {p : ℕ} (hp : p.Prime) (s : Finset ℕ) :
    p ∣ s.lcm id ↔ ∃ y ∈ s, p ∣ y := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp [hp.not_dvd_one]
  | insert a s ha ih =>
      rw [Finset.lcm_insert]
      change p ∣ Nat.lcm a (s.lcm id) ↔ ∃ y ∈ insert a s, p ∣ y
      rw [prime_dvd_lcm_iff hp, ih]
      constructor
      · intro h
        rcases h with hpa | ⟨y, hy, hpy⟩
        · exact ⟨a, Finset.mem_insert_self a s, hpa⟩
        · exact ⟨y, Finset.mem_insert_of_mem hy, hpy⟩
      · intro h
        rcases h with ⟨y, hy, hpy⟩
        rw [Finset.mem_insert] at hy
        rcases hy with rfl | hys
        · exact Or.inl hpy
        · exact Or.inr ⟨y, hys, hpy⟩

private lemma lcmInterval_ne_of_prime_in_Ioc {m n k p : ℕ}
    (hp : p.Prime) (hmem : p ∈ Finset.Ioc m (m + k)) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k := by
  intro heq
  have hpm : p ∣ Finset.lcmInterval m k := by
    unfold Finset.lcmInterval
    exact Finset.dvd_lcm hmem
  rw [heq] at hpm
  unfold Finset.lcmInterval at hpm
  have ⟨y, hy, hpy⟩ := (prime_dvd_finset_lcm_iff hp (Finset.Ioc n (n + k))).mp hpm
  rw [Finset.mem_Ioc] at hmem hy
  have hle : p ≤ y := Nat.le_of_dvd (by omega) hpy
  omega

private abbrev StripClosed (lo hi : ℕ) : Prop :=
  ∀ {m n k : ℕ}, lo ≤ m → m < hi → m ≤ 4 * k ^ 2 → n + k ≤ m →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

private abbrev SC := StripClosed

private lemma close_chunk {lo hi : ℕ} (base d0 count code : ℕ)
    (h : (checkPacked base d0 count lo code && (endPacked base d0 count lo code == hi)) = true) :
    StripClosed lo hi := by
  have ⟨hchain, hlastb⟩ := bool_and_mp h
  have hlast : endPacked base d0 count lo code = hi := beq_iff_eq.mp hlastb
  intro m n k hlo hhi hm4k2 hnm
  obtain ⟨x, d, hstep, hxm, hmxd⟩ :=
    packed_ladder_sound base d0 count lo code hchain m hlo (by rw [hlast]; exact hhi)
  unfold deltaStep at hstep
  have hs12 := bool_and_mp hstep
  have hs1 := bool_and_mp hs12.1
  have hy_prime : (x + d).Prime := fast_prime_ge_16411_sound hs1.1
  have hd_pos : 0 < d := of_decide_eq_true hs1.2
  have hquad : 4 * (d - 1) ^ 2 < x := of_decide_eq_true hs12.2
  have hlt_sq : (d - 1) ^ 2 < k ^ 2 := by omega
  have hlt_k : d - 1 < k := by nlinarith
  have hy_le : x + d ≤ m + k := by omega
  exact lcmInterval_ne_of_prime_in_Ioc hy_prime (by rw [Finset.mem_Ioc]; exact ⟨hmxd, hy_le⟩) hnm

private lemma ck {lo hi : ℕ} (b d0 c : ℕ)
    (h : (checkPacked b d0 80 lo c && (endPacked b d0 80 lo c == hi)) = true) :
    SC lo hi :=
  close_chunk b d0 80 c h

private lemma mrg {a b c : ℕ} (h1 : SC a b) (h2 : SC b c) : SC a c := by
  intro m n k ha hc hm4k2 hnm
  by_cases hb : m < b
  · exact h1 ha hb hm4k2 hnm
  · exact h2 (by omega) hc hm4k2 hnm

private lemma m8 {a b c d e f g h i : ℕ}
    (h1 : SC a b) (h2 : SC b c) (h3 : SC c d) (h4 : SC d e)
    (h5 : SC e f) (h6 : SC f g) (h7 : SC g h) (h8 : SC h i) : SC a i :=
  mrg (mrg (mrg h1 h2) (mrg h3 h4)) (mrg (mrg h5 h6) (mrg h7 h8))

-- =============================================================================
-- SECTION 3: FULL QUADRATIC STRIP CHUNKS [26243, 268437431) (817 CHUNKS)
-- =============================================================================

private lemma c1 : SC 26243 32467 := ck 22 46 0x19986e79c7827eb3f978cfecbe48549e1bc79d017655043dbb99d94b3f68d4a646e308032d5df14beec8e23fe4 (by decide +kernel)
private lemma c2 : SC 32467 39461 := ck 19 62 0x1749b499462e34887dabb4e7027f085071967ee1a51536a250d3793ade3bb50cc4f01a30bccde6aecc1fd (by decide +kernel)
private lemma c3 : SC 39461 47161 := ck 16 78 0xcc1efdce0cacc65ded9ba98dcb9c9dbab63d96984babcc79ccb9c97c657b4989a6b1ba3b6a518916 (by decide +kernel)
private lemma c4 : SC 47161 55487 := ck 18 82 0x2d5a4bbd171bf46074a1bb431de941ae21141696d6db950ea30b2571bcfa42e207143aa08696c6f91a3d (by decide +kernel)
private lemma c5 : SC 55487 64633 := ck 23 82 0x327a78984ba8a7090746d86bd4f95f44ad6a9de50de6d24d357399e9774cda6910329fd984debeed8728ea2a0f9 (by decide +kernel)
private lemma c6 : SC 64633 74419 := ck 18 102 0x1d816b7b750e524a8d7abf71da2aaf871d8fb22aefb2d4b1b8313849704aaad33367b2bea51706ad0ecc (by decide +kernel)
private lemma c7 : SC 74419 85009 := ck 23 100 0x332810666acdcbbf50813f3cda0857a05f90208dafcc72fd011f69218f00841c65261132b1b784f1bf26cde95cd (by decide +kernel)
private lemma c8 : SC 85009 96233 := ck 29 98 0x10f84987048afc269c9e8aed538682b83b0c74597abe3468d6c96d9a32118202910a82531ce456b04759c858d99db96944 (by decide +kernel)
private lemma c9 : SC 96233 108379 := ck 17 130 0x41c77082cd4eb6fba2de617adcc3470855f9005b8959a87c3156457cc596a4d0937d911f05f9eb14f9 (by decide +kernel)
private lemma c10 : SC 108379 121081 := ck 24 126 0x57cbddc731b261ec58a3e552f2c65697de7cffe1687d11600ee936c8af5f7b8dc3122f77c4f47a4005d90cbe8d8a (by decide +kernel)
private lemma c11 : SC 121081 134581 := ck 25 134 0xad8ed27b342a8c18b6896a0b6531ede5952477dc6eabbdea4e3e23cc473a438062f913d1ef113a7e4740f1482bfde (by decide +kernel)
private lemma c12 : SC 134581 148949 := ck 18 158 0x279af1cabab02705536e555b845baee1a0847e625b92b79e9ec30572511c329c1b848574505d25f57e4b (by decide +kernel)
private lemma c13 : SC 148949 164011 := ck 28 146 0x1467b4f71498665a2f9f2b10f1acba41cc6b56b7a7b0316ffa909836829931fb65dc7f65acb42d15e46f57ac1c4727604 (by decide +kernel)
private lemma c14 : SC 164011 179947 := ck 20 172 0x35f666f1a99c1c46bef7b7ba825ca756c1496ef995175144ed15158d99ff68392c7cf1588dbbb7c0a29f3e9 (by decide +kernel)
private lemma c15 : SC 179947 196459 := ck 28 164 0x156ac79e3a181e578b45696fe50155ac0857ce7a21b060b41370a4f2daba29f32a6012bb245773dcdf8a6999032625eb1 (by decide +kernel)
private lemma c16 : SC 196459 213799 := ck 23 186 0x21452ad293b95a075feb9066e5065b7e9838c4d216f2034c27d27afa39afd6e0723157405fc52381355a31b1e42 (by decide +kernel)
private lemma c17 : SC 213799 231901 := ck 22 198 0x1aa705edfcf90bee654c8deb82b03c675ad2fba08a4b74a26fa8c839275b6098f362fb53126a9559c1b64de42c (by decide +kernel)
private lemma c18 : SC 231901 250643 := ck 24 202 0x4de3710ba08bca3500efc63d95e07ccbd03034645167becae93ce77575c6f7d763d7fa4cf508dcf65c6191febe7d (by decide +kernel)
private lemma c19 : SC 250643 270287 := ck 24 212 0x5b524d7c0a2245fed6bf1c2f4ff8c3f1640119f42139ff1baabc7ced6d6497f37b246253d4ee146c3e82b62f4491 (by decide +kernel)
private lemma c20 : SC 270287 290677 := ck 24 222 0x40d9416811bff72418389cc7ede4ca28bcc49cf88d587a3f4b0f79a4ca2f324284ce15dde4062ab055269a886857 (by decide +kernel)
private lemma c21 : SC 290677 311749 := ck 31 216 0x14209e9cea874089bba8c3a965b208ccb0d16b4aab024524d86678b43b2b6cd7a299a93ad6e0c23e54e3c422669e7bf4b45e (by decide +kernel)
private lemma c22 : SC 311749 333667 := ck 28 234 0x162502abd82b1cfe195ca2c4063b6c2643a7fa881445dddbcdc3c8982e44f11e33e9c382e52072d3e0ca1a3258931f694 (by decide +kernel)
private lemma c23 : SC 333667 356441 := ck 23 254 0x3aa3597eee10c06705bfc291b53e30de7d447ed95fd5b279d7d15af9e9ef1bd87adbf4dbbf909a405da8b7fad71 (by decide +kernel)
private lemma c24 : SC 356441 379877 := ck 21 266 0x8572b235e08c270d97799852dacadbc5bf262539211c37cb4610726794051abc978f453ca62d0ca02c44521e (by decide +kernel)
private lemma c25 : SC 379877 404123 := ck 25 266 0x97a80ddfdfbc2e6a41a2b88127fd5a62495e91b2dae0967cfbef5eaea0991ef550cf792cfb9339135176d0ec00603 (by decide +kernel)
private lemma c26 : SC 404123 429017 := ck 32 264 0xf7bb0c77786ef5ff6bd8c5bbbf67bbe773bdbeb7e7778c4b72c2a57e6adb8c81bb5758ddb55cdeb69565ac6ed2c52d8de936 (by decide +kernel)
private lemma c27 : SC 429017 454723 := ck 25 288 0x65038197c8da645fde94861420b2e7fbfb5a2fdf43391c967d4502bbba90d4c1664121badf9d56cd3a2c1bbc8e36d (by decide +kernel)
private lemma c28 : SC 454723 481417 := ck 21 306 0x9d5665451b15d6fb5efa76c55ce43f9284bdbde9b20bd68544d5496bb4c16f5fce0f52e9f1da9263dbfcc4a7 (by decide +kernel)
private lemma c29 : SC 481417 508727 := ck 27 302 0xcb874f40624a03e536109d16dbb39bac3df490292ba63ab91b213b6384a056569862cbc6dfa60f49f6144f045a0465d (by decide +kernel)
private lemma c30 : SC 508727 536803 := ck 21 324 0x361f3b76c007160c21046728b34cff8749760510f01f81db3e8e9a79592dc05f5a6a339aca4c7759f30241fa (by decide +kernel)
private lemma c31 : SC 536803 565613 := ck 23 330 0x3054e65bb876d4478618c45dccb52306da3999c604316213c311127bfb13970e932c196cdd5a8a39ebd5bd06b25 (by decide +kernel)
private lemma c32 : SC 565613 595291 := ck 26 334 0xd3c44700f2d7baa6ca32091e968a1e72dd4393de9c06748805107e8a64f701de013f75d9dc57c413ca19b98f4acdfe (by decide +kernel)
private lemma c33 : SC 595291 625517 := ck 30 336 0x1512bf2406ace3f617c90f98ab6e39e2f829883f4f05857b59146a015f3c5999f8e2bb829204c9698a630148e8155da2d72 (by decide +kernel)
private lemma c34 : SC 625517 656527 := ck 35 336 0x2e10d7966ff259e6fe2f30c8eff8bac4b2b4de07b04f52769ed667e2ce5e37ee7e86737b75af31c8666458d2b937fabeb165927 (by decide +kernel)
private lemma c35 : SC 656527 688511 := ck 28 360 0x17ef352d9b71f1f7067e6d4ffc1450a1aaa52bf3a6ae17850e6c7d45127da1256c9c0e94c863123ee34c5a25e553113e2 (by decide +kernel)
private lemma c36 : SC 688511 721451 := ck 18 390 0x1ad36e9dc0a65462e51c24a0b7a80e4a7812b1f42eb9299155692250a1df13ec85cfe38ad865e943aa0b (by decide +kernel)
private lemma c37 : SC 721451 754981 := ck 24 388 0x69cafb2dd7c992c8c4b9420ee8ce971def38f8dba20cd4c219cae04e3b9f41ff08e4af636f3d5fd3abca05caea42 (by decide +kernel)
private lemma c38 : SC 754981 789343 := ck 31 382 0x13598fcbabac9caf64c6fd89bee262c91dbf3462089f96e635edb7ed252c7385e9378266d41d01d3c213004952144109792b (by decide +kernel)
private lemma c39 : SC 789343 824513 := ck 44 364 0x19235102c146fded9bd0aaa5fca7c8ee98250be00bcbe962fbeb64ad8a7f0b1d96fede54b0215ae79008ffde41f2195a5e6a3f94e3de1d (by decide +kernel)
private lemma c40 : SC 824513 860143 := ck 28 406 0xc6b77ed8c145db9fa8363ee9a228cfcd3dc39aa92d786d3a68b78bed380980f529e96a45c08a8b0d12ccaa287a963114 (by decide +kernel)
private lemma c41 : SC 860143 896723 := ck 24 426 0x294e2efa1b046382457acf4c84fa21440deef64fc3edfd1906ac5940ef9e5da20ad6b30d5aedaab911dcc9f10367 (by decide +kernel)
private lemma c42 : SC 896723 934079 := ck 34 414 0x6419ca8f46f698f8bb937313535a180cca9966b8ff896cf6e5f5ca0b869d9e356307e7a19189283c47710a6c4dfc1fe09fed6b (by decide +kernel)
private lemma c43 : SC 934079 972199 := ck 21 450 0x6eb22f64e581a754a3ff0655cc1179c395da0a322f94d6c084542d506a81f834dadeca9127905b0a01964280 (by decide +kernel)
private lemma c44 : SC 972199 1011221 := ck 26 452 0x1026474c6e95b88c5a2fb095a3be64d74363eaa910a95d3c8447d85b26f85ddcc6f7c31b70bab6ca70dcf07e26f402a (by decide +kernel)
private lemma c45 : SC 1011221 1050961 := ck 26 462 0xfbd72df51eac375b0ae3ec99850d46f0ca351f2d807aaed6ff5ca7425c75cb5c7221e5ac28d96ae34e42159abc3562 (by decide +kernel)
private lemma c46 : SC 1050961 1091477 := ck 32 458 0xa7fbd97374ceab6f73dff2e91e77dcdea7e5f731f4e4ed5817eebb7bf7b9d6bb8cd37accb5ae6e1ade75bd5aeeaeb57beb3a (by decide +kernel)
private lemma c47 : SC 1091477 1132597 := ck 28 476 0x17cfbe40e3d3dcbd60d18c7a72bd2587d608c8e77dd7ddaf95be18d930842c868e20ffb75e87e56131154285933dcad5b (by decide +kernel)
private lemma c48 : SC 1132597 1174519 := ck 34 474 0x7fbab620e9d6b516f49739f4c4f6b07141e3f6ae8103816b0f5a682c8b5ec684d33e8220b95addeabddf78f42fca6f16ae3aee (by decide +kernel)
private lemma c49 : SC 1174519 1217443 := ck 32 488 0xaebbcd775ed3bf8d73bdf735af73b7eebdcd333aef6fbceed1e82f3bd67ac723ad6e7bb573a2df17b6af1dead7d6b779ef50 (by decide +kernel)
private lemma c50 : SC 1217443 1261069 := ck 24 514 0x6ecf78c688ac2afaee08e6405e8a6ba5b66ba5d39d2cc3ae3b7c867ca09039d89003b86e0c90cf45b3d6ad22dfb8 (by decide +kernel)
private lemma c51 : SC 1261069 1305449 := ck 42 488 0x43194c4d91e93157979c908d7eaae210fce4d7ee039a63df5c5b921aff5018d85d0c97570209146bff4f05218a25392ffbd0da765b5f (by decide +kernel)
private lemma c52 : SC 1305449 1350563 := ck 26 528 0xb59343c7ef4170bf597368d254bc09d2ea84e68c2c5d9b6c521c5f761d840086fc2be5ef02c74c549f5f924d328b49 (by decide +kernel)
private lemma c53 : SC 1350563 1396531 := ck 30 532 0x167b3fa24c4199f3fa0ef2ff61711971b9cd06f0990ccb83faaea84f2a0a5eceee310aa34f8e98cfb1e94fea99a47d3d524 (by decide +kernel)
private lemma c54 : SC 1396531 1443341 := ck 30 542 0x16a9fddaa946c494b6c1c5fa37bcb33ec2ee7cd654e0e179bbe4bcf503d2385e06fb3007b281e86335d351561283df0473f (by decide +kernel)
private lemma c55 : SC 1443341 1490843 := ck 36 540 0x3039992dbb4e9183d32f4622fb1bf22366566aafc1d0b0d4bbd67676bba9e16886e1c24145af1d32addd2758d2f6a54d6d519cfe (by decide +kernel)
private lemma c56 : SC 1490843 1539049 := ck 38 546 0xe3e0d0e128a66fe653b2e231ba8cbdd01c7ec235368b61f70ba0c8fd9c0ea1d643b2948f2700be50a1163c40cd3b43afa3487a692 (by decide +kernel)
private lemma c57 : SC 1539049 1588121 := ck 21 588 0x7e35cdd28495161991654aa36ca27eab6843dc1be54e23723601a3b03d71963f130dd6802cb59ff805aef018 (by decide +kernel)
private lemma c58 : SC 1588121 1638107 := ck 31 578 0x10d9af067fe759b8df33e2a4ee66acf6a8516c05c681fa1502f78935e769114a436647d7437c4a3ab1224b4418534b493d2f (by decide +kernel)
private lemma c59 : SC 1638107 1688837 := ck 24 600 0x57a54f7aa9b3b05749a2d5fcf6ee5ce6eaeb95dc6f13071996d89d9d18473f3fca08f8ed01403de157a357abbada (by decide +kernel)
private lemma c60 : SC 1688837 1740241 := ck 28 604 0x164d5bd9ff50c8f9e84c3bf27c11ab792e0344fcea05064e5da51b635cc46f331b882a297bed727d1719467a3583d880d (by decide +kernel)
private lemma c61 : SC 1740241 1792339 := ck 33 602 0x9efd427c58ceff727f5960fba2595a6ba77b275c69af294cc07180b9f77a0640e2d0ad91dd5300003bcf9727cbadf84468c71 (by decide +kernel)
private lemma c62 : SC 1792339 1845331 := ck 34 612 0x7472f8de72336c952339c4545bf2b366dc3f651de8d7f5bddc84922509f03b96b576de73bd17d65dc7e673b7bba6b22eb1cd3c (by decide +kernel)
private lemma c63 : SC 1845331 1899167 := ck 28 630 0x17b000d041164c409fd2fd1fd7fb019355311a1ce13022ff3236a284ec065e6314f09cb94669b0d498636d2b2b0142400 (by decide +kernel)
private lemma c64 : SC 1899167 1953799 := ck 30 640 0x1764bcad88b172c7ac6c4711de333ffe94bc0151859e45b9418700e97993e7af0513a5b758a99b7c5640859eb50b9f91ef8 (by decide +kernel)
private lemma c65 : SC 1953799 2009113 := ck 30 650 0xed29af821216f18e04abe3031f5edadb96d22a150b0c1c2c89269941033978e7e2bd86e7b1fa0520207e981cc60e57d7e0 (by decide +kernel)
private lemma c66 : SC 2009113 2065187 := ck 24 672 0x451aec3814764d0d6ffba89c6888b1919310ee1d6829c4df3edc8018b10f5a6cc728e524a77640c38ce9cca3c60b (by decide +kernel)
private lemma c67 : SC 2065187 2122189 := ck 31 668 0x140b397f01322673f6a129c5f9d3c4902fad23f0540f8478094510d6a43d8c44204cc9fa12f3b6b4a673d3c63e713dbbf415 (by decide +kernel)
private lemma c68 : SC 2122189 2179867 := ck 41 656 0x11ae12bb632cb8735c876c7c9d9126c13dd6d56a1634bc5b7588bc446353266ce70d8b7aae370a5d06d62f5cc998267c39f588e0b42f (by decide +kernel)
private lemma c69 : SC 2179867 2238361 := ck 32 684 0xc337ff77defeeabcbb9dc03d0d7b9a3eb0dbfb7cde16fe6f7a56b3485f3becb1be63788f358c6f10ad71ace295de338de37a (by decide +kernel)
private lemma c70 : SC 2238361 2297671 := ck 37 684 0x199090e6602f87b8507db722ba1e126b2846d2943b22e549244e916b2fc5c693cab1114c0f5a4402c65194a5542ff786e83e2e2cf (by decide +kernel)
private lemma c71 : SC 2297671 2357837 := ck 38 692 0xd201eae659fac998c36506f4bb30af282b916f1179ce9ba878157bc85f8910ccf77b0d09ac705e571ba45cf93d5225d2e2ccfec8a (by decide +kernel)
private lemma c72 : SC 2357837 2418613 := ck 32 714 0xc6ffeeee7edca39d6ebb3f779df780f5c3ebf2fcef2fcaefbbaf37bc623b05794e56efe5e4cde6bba6f1335e75d3cd9aef50 (by decide +kernel)
private lemma c73 : SC 2418613 2480339 := ck 29 730 0xbd7dc1b4fc63108c7bb7a2d8158a72cbbe329e419593251810aaf1ab4c21b52d9ef963e313bdd2596dd840fc6b291291b (by decide +kernel)
private lemma c74 : SC 2480339 2542549 := ck 23 750 0x382b6e5c7e9a852ea13b456536e543fd27829ca2ac63e17c07a206364f8ab4a1c03f9fd92c29e92b6f0704b66e3 (by decide +kernel)
private lemma c75 : SC 2542549 2605943 := ck 43 722 0x42cad6dd7cb9731b7c57c789a64d26a172681ee1f4068851b84ba3a5705def655f7009c521f8af32b8f39c8a3c2f0edb72423204e1345 (by decide +kernel)
private lemma c76 : SC 2605943 2669977 := ck 31 756 0x121a76fd324598b0d67bc2eb69824d42d15c1d44d8de2ffc5e7cc887e0575f871547e0586b06bd89709b4959215691e11c0d (by decide +kernel)
private lemma c77 : SC 2669977 2734763 := ck 35 758 0x45538be050e8f8aaae0a2411777c48133253da440871b01da0b3d816c22defa1c0ccf4172cbc4f0c25fc27f17f1c6610a536b31 (by decide +kernel)
private lemma c78 : SC 2734763 2800333 := ck 39 760 0x6e1b9503b0f686f2836baa2753f934f36530036e10724e976571519079e097dbfd3de118ea20413730f049121a85a2ff3deaba8423 (by decide +kernel)
private lemma c79 : SC 2800333 2866453 := ck 33 782 0xbb6f26d680f52d72af0cc830bf6c4a25f0895d65e70e4492589c0b098d7d5d249774a870339a73af99bfbc374bc4b76752334 (by decide +kernel)
private lemma c80 : SC 2866453 2933687 := ck 30 798 0x15132b31fd0a25cc0ec7217dac3203929128704f87740e65bfcdc5972cd744b4556b89df9fe1ccff1ab07eaceb65e0ebe36 (by decide +kernel)
private lemma c81 : SC 2933687 3001643 := ck 28 810 0x17f63621b2cd136edfa2f0c12b2c49dc09b2ba2ca875a6f2009f77b0078d17a2d608e2720c2f2f4478d2ec7095325a1ae (by decide +kernel)
private lemma c82 : SC 3001643 3070213 := ck 33 810 0x497fae5e39b3588fc447f5ba36a6f13adaa036bc3393e800fd3b1da7b858e6995dcf0aad6fb794da75f1202492cfff61f60fd (by decide +kernel)
private lemma c83 : SC 3070213 3139837 := ck 28 830 0x17fc1a90fb95bb1fd5acedc2e8dca689da72dedfcebb317874c4e12ac3550b68e39e7d7a9e4022f238a62cb6ee8f578f2 (by decide +kernel)
private lemma c84 : SC 3139837 3210227 := ck 31 834 0x116aefd78ae027b9e845c9ae198c35b28bf36bf3e1d2d69aacc21bc90c2b7ad07881e6856c7ba23dc85871b6f39bd7d660c7 (by decide +kernel)
private lemma c85 : SC 3210227 3281183 := ck 33 840 0xbb6b273f38f28840256a421525cf1557b1b9ff8650dc0ff90d9cb1b438f5f7b5910306f7f2d50bd7ce04db022a69c98ef0ff6 (by decide +kernel)
private lemma c86 : SC 3281183 3352919 := ck 34 846 0x4ee110eb8435ce1fb1d52901fb9633639aa42b1719eb4f523315451c9264c1caa17afbd03ff5e0db4206a389c214ba241d2907 (by decide +kernel)
private lemma c87 : SC 3352919 3425663 := ck 37 852 0x12429bb8f7512d12182c045a318249039bd3eb9fe676c04e84db6881028e4f4b4f2914172d40d7c862a4057f6293d418de401954c (by decide +kernel)
private lemma c88 : SC 3425663 3499129 := ck 24 888 0x49b9847d9ef794ed7b1975ec7e6912b501cea76241a3927ae6dd36bebb4f475c415d59cd3f822bb231ef44c83d40 (by decide +kernel)
private lemma c89 : SC 3499129 3573391 := ck 23 898 0x3a83ee39d8e185ea444ed446fb13ce123cb39589ae16c186a3e95bbcb548eb66c17f22d4968976ef8944ef90d59 (by decide +kernel)
private lemma c90 : SC 3573391 3648479 := ck 21 912 0x9666f33e385f0cd19dcb84fde6836ccd31a5d6e14ed098f4043621444983a030c432d2341d640af3448b7218 (by decide +kernel)
private lemma c91 : SC 3648479 3724261 := ck 31 904 0x135f00792812b0948e9d13b89cd90520db17985ea5e288f0fb7b04505da4c6bac490b3ae2bfb7c2fcd3ff19619e1afabc8d7 (by decide +kernel)
private lemma c92 : SC 3724261 3800777 := ck 28 920 0x110f96d14d61c2adbcd8076e8e9d113b528de9b0cd799c94c55e98f6c60bb8471becf289e6550757b958be83318516cc4 (by decide +kernel)
private lemma c93 : SC 3800777 3878107 := ck 30 926 0x1728b9789f7713d950bcaf9bb15f9f4363dbf179b61aa8c4b57a928a026f9fd0ce94a7e0bb62cccc2dea6abb12443697628 (by decide +kernel)
private lemma c94 : SC 3878107 3956311 := ck 27 940 0xfd283c4cdc25d2e1a7ddc89e6602ec1d418a2e611b76d94097d4a36175569ab2d83c68a186f17fa7e8130c1079e40de (by decide +kernel)
private lemma c95 : SC 3956311 4035439 := ck 22 960 0x13806a8ba8f9983065c6d157632638449478e1743c982a001249257393c0a3ed5f87fd311e7676ec0b8d52cf2c (by decide +kernel)
private lemma c96 : SC 4035439 4115021 := ck 27 960 0x10066a07e3c54997381d46a441118932464f1ab88a94a43da853d360513bb2039131ba170e4c425e49c797afeaf180b3 (by decide +kernel)
private lemma c97 : SC 4115021 4195327 := ck 35 954 0x40ec6a4202e6c9347766e865bb145ffeba0b0e63a350f706fa57bdce3826fe5d3aa25d2cd3b2ff984ff8f4f535b1f8ff41757c3 (by decide +kernel)
private lemma c98 : SC 4195327 4276739 := ck 22 990 0xe621b3f98f481aaa85f11c30cf8bb165de19632517a2ddd7b582f1cd023dad5e82f43d85c2e7b6a8c8911420d (by decide +kernel)
private lemma c99 : SC 4276739 4358843 := ck 33 978 0x9d4596318173b5a9abc45d30bd72ba7ff88994882ab50e005160896de6c7c3747915eccd695866de45f2d18a1e2f09591358c (by decide +kernel)
private lemma c100 : SC 4358843 4441729 := ck 31 992 0x1429d4a1c593261773fd1137609ba59cfa0558932bfe57e3bd5bf12006c391b2179c76e875963eb2356e02c4a1565997fb09 (by decide +kernel)
private lemma c101 : SC 4441729 4525693 := ck 19 1026 0x2fd31bcf8504d4f1bbd233ef62769b53c79ad7e7e0f22609ab9647dcf2e29a4f031e68e9132b3bb283430 (by decide +kernel)
private lemma c102 : SC 4525693 4609921 := ck 38 998 0xc4963ffd0f5f39cbc684e27dc896551d81a545fab5ca3e2cf799b4649e111c33b54149bfa3ba2513e9550d585a0b136098729fd07 (by decide +kernel)
private lemma c103 : SC 4609921 4695239 := ck 31 1020 0x10433a0138e34aa7c2fd9b8415318b377be1e537b4aec26aead1896f8d8cf99e7927ba9f41f920823e0aa2c54977954bd38d (by decide +kernel)
private lemma c104 : SC 4695239 4781197 := ck 31 1032 0x103d5a5fe7367d974ac12355c8600358077c38f0fa193c2c5e6c15d91389a7ace5d2b51288ffefb9610421bdb04b74cf0db7 (by decide +kernel)
private lemma c105 : SC 4781197 4868173 := ck 22 1058 0x1a43492f0c8483ed992936cc253e9868935b426b1700a57fc6587255ed99a0216b8c0fb01c536d3a43757c0091 (by decide +kernel)
private lemma c106 : SC 4868173 4956023 := ck 33 1048 0x9f013bb9bc9d5c28c8bc516f59e08eca0f1145b74d2416e4ae4fc9e6a4532018277fd06e01feaed789e91960acd7a73351e55 (by decide +kernel)
private lemma c107 : SC 4956023 5044267 := ck 43 1038 0x32ed28a33fe149b3ed8089a19f44ac7840bcfb8883a29af57887014bb95fa8d1f8e77312c3a85866be8767e1007d7683d525cab884730 (by decide +kernel)
private lemma c108 : SC 5044267 5133187 := ck 42 1048 0x6b60f1d274a9c2cdafbeefeef848ad3912415f236bde3c0e46232cb75c3f5787bfb5c796824b04b936273c026144a381cf9a9dc15b92 (by decide +kernel)
private lemma c109 : SC 5133187 5223121 := ck 34 1074 0x307e0740857207655b2a45699ee79ca16c3f02424f42ffd6c3f671a583cfe6b0a4779bbb72161b2abc15b96e5af5343a8b08eb (by decide +kernel)
private lemma c110 : SC 5223121 5314037 := ck 20 1114 0x12dfc1de39674569edee800fdaebe0939670ab748a00b29ea966991dd3ad4be1fd1cc94ab6af9247a96dc95 (by decide +kernel)
private lemma c111 : SC 5314037 5405717 := ck 29 1106 0x3bb3714713a7117d5286d91538e83fbc4d79587f506b7897a3793b67c9ab53003c949726ebb2e826d943d15fe92a877c8 (by decide +kernel)
private lemma c112 : SC 5405717 5497993 := ck 32 1110 0x63ffec276fbdbddcd33ddcfd7b699bcd31be6e5aace57dd6d7c571bcd6f9a07439bf5646f15b5ed7b3f78c571704eb2a6750 (by decide +kernel)
private lemma c113 : SC 5497993 5591137 := ck 39 1104 0x6ea11292a53e9722b281e942ca74d1af95394d4413f029460e734d41c380e815c8d85268153f1221ede6c81741692a6042233ac2e4 (by decide +kernel)
private lemma c114 : SC 5591137 5685049 := ck 32 1128 0xfc7dfc6b1ecfb1ef7b1d354d9c76d5c6251e3f66c6f1a9d27d7cd92ae37de6b795e39bbe21a03ebcbeeb9d5a58d6f18c577b (by decide +kernel)
private lemma c115 : SC 5685049 5779867 := ck 32 1138 0xe5b5fb673fb7edfa927cd57b8e6b17942fecdeb69c39a9b336ce75ccef3cd4398ce7999f33a05b5cccf7acce19b5759de755 (by decide +kernel)
private lemma c116 : SC 5779867 5875439 := ck 32 1148 0xfd73eb6bdfbfbfed735bcf9b7ed31deeb3ba423eb52a8ef31ceef38ee75a8d2bab537cbbab4a5a35c82d86d2b98ef5ad405a (by decide +kernel)
private lemma c117 : SC 5875439 5971877 := ck 34 1154 0x594863f3d6731d7946fdcd71c1ab9072f62540e1eeec2a919f685cf10ca62c5ba76f3a8ccb319b739561a55706d0ee4eebb8a2 (by decide +kernel)
private lemma c118 : SC 5971877 6069029 := ck 40 1152 0x305f2f68f27b8c27a01ecb53dc04b364c61e57b9a2642dcb25851b7b749eddd1dfc4bff99d5615afdd5fb053a90f978bdbce148e7c3 (by decide +kernel)
private lemma c119 : SC 6069029 6166877 := ck 30 1182 0x17042cb176845fe0ec2127c0cf42d1ef90977dfa2fe000d6a9e61e7e627ffaff11d2eb894e9dba681f7bb967ad81618d5c0 (by decide +kernel)
private lemma c120 : SC 6166877 6265561 := ck 35 1182 0x2bdb1a88c36d696ae9492fac2f0e4624bb6137d01b2719fbb66fc4acc3bc29adbfd4b831f59d9069e64fce81ab00750da2a5012 (by decide +kernel)
private lemma c121 : SC 6265561 6364961 := ck 46 1170 0x22ade5e7a480fa937f981dc00fdd1acc37e889b16b3d73d0ef28069b7c13960f074548436f21f8e86f3be0dcc153bbbd7ec958de6bd7978 (by decide +kernel)
private lemma c122 : SC 6364961 6465133 := ck 28 1214 0x15683f4c39b0ff68e0450627800db6bec262a4225508e1c5bf2c0ed7a08b73275e19fd5d9ece1897be37936d9a0c302ee (by decide +kernel)
private lemma c123 : SC 6465133 6566179 := ck 29 1224 0xfc1002b370046f7b3892615f088ac0589e1ea22632080a81d60a05d59878e81d004f7f3fc61a1cc0d9e2672679471fd43 (by decide +kernel)
private lemma c124 : SC 6566179 6667981 := ck 26 1240 0x7759b424ecbe5379e737b2915c828beb90615baa6d01eab400122b773e7e6961f6e71f64bb7417da46ad3497ff5481 (by decide +kernel)
private lemma c125 : SC 6667981 6770611 := ck 38 1224 0x7219595ab79907cde4577543f9889f1e2228bcd37919872dc49d47a8a418f4a121fc5d5c0bff71c43f92a364f8b100c11e8860020 (by decide +kernel)
private lemma c126 : SC 6770611 6873871 := ck 40 1230 0x29a85ddd9cf0a9d442d969134423d3f3471e269ae9c5db698633d67cd8312a2052b40aaa77f15253535fdfaefc1f56595a1a35f7173 (by decide +kernel)
private lemma c127 : SC 6873871 6978019 := ck 33 1256 0xb92ecf9244ef0a6d083c14bb328a58d48fe298eda4e1dc4832c38d3651ba1b89a24fdfbfc90524e9fb300e5cc5f7430b0e2ca (by decide +kernel)
private lemma c128 : SC 6978019 7083071 := ck 31 1268 0xeda740c3405c1c34d20165bf75d06389ecb6ee30711e848c390edf38284824972c16bc0095de8b8f05eab38454d54f94996 (by decide +kernel)
private lemma c129 : SC 7083071 7188703 := ck 35 1272 0x50ad4aed42c7df327c5f87cadff557990ccde9f56a0da110e9ccebfa81e22e07019cae6574e5e71dd41514e2ecaeed77237831e (by decide +kernel)
private lemma c130 : SC 7188703 7295059 := ck 37 1276 0x180161233ad26080c042482040cf89ef6b0f9b6e656610c366e6a5e48266b88faec3dce6932c8a8b3b2cd49519f67690e1edaf9a6 (by decide +kernel)
private lemma c131 : SC 7295059 7402561 := ck 33 1294 0x762aa59c607a17aba01137da5c643da56f49fa26583fafd365359f4e33e7aa0a6c98016b6582154180c5cdb60907c7a8c94a7 (by decide +kernel)
private lemma c132 : SC 7402561 7510511 := ck 30 1310 0x11f761a4c89d51a429ce993c4ca4e9297fc3478a77a31ded0fd3e1203b8520ccde62c7960490bd16c25da85be869f32785b (by decide +kernel)
private lemma c133 : SC 7510511 7619357 := ck 27 1328 0x149fbd0dfba10b927b9be5b34abafcc7290982c5896f08b00d17f1844e6037fb95343a32b381749a0613156c09a1cdd7 (by decide +kernel)
private lemma c134 : SC 7619357 7729157 := ck 33 1324 0x160352efa9935c52e2b0db8bef338a734adea3e71a3c2f592c98fb77efc6a5104f97f62fc8c9946440972fef2b6a416753434 (by decide +kernel)
private lemma c135 : SC 7729157 7839379 := ck 60 1280 0x15166cf918b5b149ed77fb689dbd0ad57eff8ed57e6232f17e15a0cae46e368e3c28b64be69ede71546ba9c16655f74b7a2dbc60b2711d9207dca33 (by decide +kernel)
private lemma c136 : SC 7839379 7950779 := ck 26 1356 0xefc76277bb181aaa8bbebbedca49824400bd00f1e0c883e10bc96ce93f6db648ca939c83445a87d94114509962f592 (by decide +kernel)
private lemma c137 : SC 7950779 8062757 := ck 34 1350 0x5d952946434f9cf8ca6d6d48e7315d7e72bca737d66f2ba7fe26314f94eec41f7d54215781e81c2ffbdde162b05ae0d68f5e11 (by decide +kernel)
private lemma c138 : SC 8062757 8175679 := ck 36 1358 0x2565e58734de79f5892266176bb7851c630748b42023e5c5955e25235bcab9062fce2daf4d1b1af9278386d9cb8a65c071cf91eb (by decide +kernel)
private lemma c139 : SC 8175679 8289161 := ck 31 1378 0x1428131c74d411dc3212d5d03b8971d0a9847d7c4e9c25564b8f72c85ca9429d2bf22298be1904c32a2a96a718b3d8a27f79 (by decide +kernel)
private lemma c140 : SC 8289161 8403727 := ck 28 1394 0x17e63302cf2983426dbfb410c5597312ec17201928f7bbd4615dbccfed5c1c416dca409d0a1e585f9d700ecf025b47876 (by decide +kernel)
private lemma c141 : SC 8403727 8519053 := ck 44 1372 0x143e76785ab94b6d70d89014a5a560babea701903f6b40690098ea3f377ee19fc07b5bc91450ec6d09588824d85440cea7496335c96b47 (by decide +kernel)
private lemma c142 : SC 8519053 8635093 := ck 40 1388 0x2c522d392d6ef12117f53bb273739cb6002972b91dedb5232484281b0029d182c86571f9ba1e685f906b27c2773f2f7f5ccad29240a (by decide +kernel)
private lemma c143 : SC 8635093 8751949 := ck 30 1418 0x150b9f98817abbb0fffea3c9be2e23668489a6a16b0ba3d451a84239b5ba410e13b026a0b19c748ba6d8c0d533b2d685cb7 (by decide +kernel)
private lemma c144 : SC 8751949 8869477 := ck 45 1398 0x9f14b21ea2805c465d178863eb7c322025ed21e2153001ed9430784db899b2010d9e1da5cf4ebca781f88a2f4d8f890609b60216048cd0 (by decide +kernel)
private lemma c145 : SC 8869477 8987851 := ck 35 1430 0xfd360e4d70354fdb40cea3a292dd7931c290b5eeaa3175b8e40083788352e96197b676b8f667e59d5eb54d790364c0ea94fee1 (by decide +kernel)
private lemma c146 : SC 8987851 9107051 := ck 41 1428 0x1556eee2bb7cabcdf71f1ec611ba501223202b5149dc651899fb1320655aaa029ffccd8dbf94f5af6f2bfcc6a77e3d66783d31b18138 (by decide +kernel)
private lemma c147 : SC 9107051 9227131 := ck 40 1440 0x35e7b00cd5241c4501dac96c38393c22e7c3075dd1142366ea8d2dd5235006a05d054f47b16a9565996f34b27b0fa564e7cba0ec4b2 (by decide +kernel)
private lemma c148 : SC 9227131 9347879 := ck 31 1468 0x10bcbae07fa8f893534d4339c04c2849887567546df696a3704f21dd4e4783decdbce1f3149d8696a141edcdc5f0b80ab90e (by decide +kernel)
private lemma c149 : SC 9347879 9469451 := ck 34 1470 0x7abe9a07843cb1bc25aaf5fa7965690890f9c0b6dd589092216b38ab07525c30d6b957eb3cd6a1aeaa1d0d69f04d6b5b44633b (by decide +kernel)
private lemma c150 : SC 9469451 9591767 := ck 36 1476 0x30383698a99af891577c6992e143ff215f11ff028ec1d675a864bbaed8f913b45772f2cad918a65e12e3385f29e56b3988dc985d (by decide +kernel)
private lemma c151 : SC 9591767 9714941 := ck 38 1482 0xb304fdfc18c649c230d479b3ee0ef2216748dd2f65a2f0029ca8156b8d18e38ba6af15c8c7b730c6dcb07b0da83ba9d7e05ca9c12 (by decide +kernel)
private lemma c152 : SC 9714941 9839021 := ck 31 1506 0xbac5e6cd198f7b21f027099a7c16542cabf47568b118f61dee6a0c2cfc47f3c3c7a9b0b07e0b2c54532ba0b47c8f968b78c (by decide +kernel)
private lemma c153 : SC 9839021 9963839 := ck 33 1512 0x6b9aabffd0269f670738124cef07dc5fe6992ab677aefc2df70934530f0eb09aed730076fa9d9fb7a17715181cd193a3f5809 (by decide +kernel)
private lemma c154 : SC 9963839 10089389 := ck 32 1524 0xde31ef6e2fe2e5eff5bd9ef7ef699cdfbda6efbb96f12ddbb3bcf7a05bb6ef34f9ea71da6773ef5b8018fd5b56c6a7ac4f59 (by decide +kernel)
private lemma c155 : SC 10089389 10215619 := ck 34 1530 0x782ec7ade26fec182afe73e1ab6a94004a07cefcea44946e8cc407e202e92b07faed53b2e1c3fcd4649ca638f5e2574849b348 (by decide +kernel)
private lemma c156 : SC 10215619 10342921 := ck 29 1548 0xe89cf99bb546363416db11d4372ec434d5957b9f3eeb32fde97767a26a59d977b8fbb558d98c65fc965659c01acfc439f (by decide +kernel)
private lemma c157 : SC 10342921 10470917 := ck 41 1536 0x12499385af19be3f5a70d55deb7feb9ee4992ca4d5d698f7b9a43ad04f00a7eab75226e348bf158bf0de86cb4010b61ff5829c4d9d7e (by decide +kernel)
private lemma c158 : SC 10470917 10599683 := ck 30 1568 0x125d9fd66c866f9a3f998568ff9e2abf333a2e5b49eddd424bc25b46f997882b86604bd64eab6c27019329fbfb528d09a53 (by decide +kernel)
private lemma c159 : SC 10599683 10729259 := ck 33 1572 0xaf3150509f7bac36051e2de88abc2017583823026e60848091f1ae5cdad6ba3d746abc89260e1fa41661bfc5abc5715ccf794 (by decide +kernel)
private lemma c160 : SC 10729259 10859801 := ck 32 1584 0xbe75947bfeedaf8f5bace6bdcbeed8eef98dec1a96774e526e9ef1bc6f58cded88ef9ba6f79def55ceefbcbe57cef72d36b8 (by decide +kernel)
private lemma c161 : SC 10859801 10990787 := ck 37 1584 0x1371c882bee9c8e4799dd79ba8f57c1be1151e537054e1cbb1a45c6b3bd4c65512ef4a6cc48b54d2da8609adf2eb44da2d8c5df21 (by decide +kernel)
private lemma c162 : SC 10990787 11122451 := ck 57 1554 0x52fc9cdfec14ceba7367a506c4dab19de80b144e71fc15074c2802317292d4e707ed99efba3c4a102cfb0854c2c23e44d02ff0128c9417aac5f30 (by decide +kernel)
private lemma c163 : SC 11122451 11255203 := ck 46 1586 0x2a5db6e72df91e7e5b3df6ebe10057f46d9b25ed3b7b68a3d5e542e9560a6dda979776af8e061d7422735fccd41822005621aa97eebb732 (by decide +kernel)
private lemma c164 : SC 11255203 11388661 := ck 42 1604 0x495aae17ba0c526797247bdda5db887149f8309a370856fcbf8171765d0339526a435eff38640858dcdf0a6818ddd0f4351542043570 (by decide +kernel)
private lemma c165 : SC 11388661 11522743 := ck 62 1572 0x138ba8654ffd1dc70ea81c4fc04f0de39d6e688a48a8ceb26bf51e8b75232052c4c1cc680af936fb50a2cd21e00868324d0c48ca9477d46f0f2376cc (by decide +kernel)
private lemma c166 : SC 11522743 11657879 := ck 39 1630 0x636895b48b5b0a4f5c1f622b56cbbdbe8fa75a451535d730fb652deb825db977c6c5f30b8780e79af457352c51a96140752375f444 (by decide +kernel)
private lemma c167 : SC 11657879 11793703 := ck 29 1656 0x1894861ba469971eac2c43dfe98c85c6cfcf73fcce3f163da0053cfafaae4563e69a477792817314caee5e7cd8e466f970 (by decide +kernel)
private lemma c168 : SC 11793703 11930291 := ck 39 1650 0x4d3c63b5bf2ce349ed505af510d8aa53a8c0246576126fccc7548c30f5292af695b22417afebf49943decdca656dea464f4c1c103c (by decide +kernel)
private lemma c169 : SC 11930291 12067681 := ck 63 1612 0x475c67b95ea56704adbe765d81abb29881bec3bed0c4dd9d334ef81c1cbbb9248c9330a4d72bdba8e1ac4de12f6b42ced3bf30a0cc2000f1ec893807 (by decide +kernel)
private lemma c170 : SC 12067681 12205903 := ck 29 1688 0x148c95ffc2479f7dd796ca84e9205e67879d14302e6443129620766bd0ca06f3172e049e2fa4b15b485a87a2c143da998b (by decide +kernel)
private lemma c171 : SC 12205903 12344987 := ck 27 1704 0x14f24ca10bb55f9360c7f1d557ded78a4286e4812fd89bccd2d06047cf29e6ffd8efe7608709747a76b3ff558b9a6a44 (by decide +kernel)
private lemma c172 : SC 12344987 12484741 := ck 23 1720 0x7a9e0f0029b53404cc3ccc1e2630878c004382ab857f7522826908472d08c6fbef428c2b8f1242c50471288063 (by decide +kernel)
private lemma c173 : SC 12484741 12625429 := ck 33 1712 0xaa2e7d8e5f6b4a166865b05f7838eec1a6ed11b61a35a921a09e7fe5b7d9f6fbf303b5e591e8ad71d8e42dc5b450faa420c08 (by decide +kernel)
private lemma c174 : SC 12625429 12766907 := ck 36 1714 0x2d9dfb46514a99ac70910aefcf4d39e4b81d58bf937a501b1ce1021a34a95c4af250127f0411ed979b2f952f18ee2c5368a2a1e6 (by decide +kernel)
private lemma c175 : SC 12766907 12908873 := ck 40 1716 0x35ef41c53af3c40916fdcc63eb7b9ccbcf0308b1650cc8f2961be0a20d57ba46df00e44da8ecf6639c8227353c17abe45b7e8e96e31 (by decide +kernel)
private lemma c176 : SC 12908873 13051723 := ck 39 1728 0x62bbf4deeac689ebbc396cca4678a43e1218999eae3b09fc78d48538c7940648cf4a5a7d45a7df9925b841db639c85ae9c0bb20a39 (by decide +kernel)
private lemma c177 : SC 13051723 13195517 := ck 28 1762 0x180501d6df02f854a8b1a38ae4de9d0eb438bd66c2cabddb5ee1396d96df1d6ba6b9357b1a8e686935d4f5291a18a62cd (by decide +kernel)
private lemma c178 : SC 13195517 13340113 := ck 28 1770 0xdbcabb58f5eab4b8d44912ace35cc930e953b10be91b8ec3299474a1bc4e24b99871ee64f91adc5f124c46f98dc18ce9 (by decide +kernel)
private lemma c179 : SC 13340113 13485443 := ck 53 1730 0x4b395ae326465d6ec01abe8047008710f2deb91e82d09a913366d0a9d68db749a771e7221cee4a46c9d5469d117f5e604111e294d0efa12c389 (by decide +kernel)
private lemma c180 : SC 13485443 13631689 := ck 35 1776 0x42e91bb30dc169949bf24ed69cf6c095ac4deee740d77d45b924771fe90b51ea5a96d9116305cf985cfbf635af22abc6f483e5b (by decide +kernel)
private lemma c181 : SC 13631689 13778659 := ck 34 1788 0x77e3c23085653043c62c4ff10ccbb67b2152f286496992b7c25fccb3bf2da809f63f6cfa4ccd74c65edcebd8569b9958f57925 (by decide +kernel)
private lemma c182 : SC 13778659 13926443 := ck 27 1812 0x14f2d35a8ed4c03e60e3238743ddded9fe741b8d00deaed27f6f9975acd49f1f19737ecc6125b25c17b6253b155af55c (by decide +kernel)
private lemma c183 : SC 13926443 14074943 := ck 38 1800 0x8f7181874fe3d5b9a454cd045f305fd7f5143ea8958f1373bb216255690b0bfb0f432a3e3a5d0527bb51445dfdff03a88b1b896a5 (by decide +kernel)
private lemma c184 : SC 14074943 14224363 := ck 36 1814 0x21474ee008d6de7df7608a1a868e641e08c5093b8403dfe56cc8bd48a667084b676e846d2f065f5d856e1494bb2042c504c45670 (by decide +kernel)
private lemma c185 : SC 14224363 14374429 := ck 25 1842 0xa31dc2021b5edfe9fe70806ebb7dd50cfd6fa1246feae72e1f07f3eb3114a0f047bfc823160b6cbff805df36ac039 (by decide +kernel)
private lemma c186 : SC 14374429 14525299 := ck 42 1822 0x832e24b14833da989dd8c712717c9e18292dd96ed85c7a92da491641fc7bdcf0b7f09dcf260879cce8a90bbba754d0e4fe1827c4bbcd (by decide +kernel)
private lemma c187 : SC 14525299 14676983 := ck 33 1850 0xb94776fe0fd58e7d878eb2c158f39d809c061abaff94e0fda44f34841fbe595c438c546b303c5cba62e0b0c4fc8cff531c132 (by decide +kernel)
private lemma c188 : SC 14676983 14829589 := ck 34 1858 0x75ad1f32d05cf588d609011dc456024200415e85a38589695c3db53b18c5d8d6af67d84bc6982ed205083cfbef6aec3f22ec46 (by decide +kernel)
private lemma c189 : SC 14829589 14982553 := ck 60 1814 0x1bc27676fb3a34b85bbaaae84e4722930731b82830779c7ec0de936c8d4c92766dd8cf4edfd4ceb98294e8aea87b1a27f36db1ad593888183972b (by decide +kernel)
private lemma c190 : SC 14982553 15136453 := ck 49 1848 0x179d916f93b9dd3a673b6b0284a9508db65888aa6a4220f46290e640ca87532a4d7e661984445a5d2862e9ee6189e6bf6cda68910832b5e56 (by decide +kernel)
private lemma c191 : SC 15136453 15291547 := ck 30 1896 0x11f95f7a4f463a3458422a7aaa3bed2d8484d82e91d8b09df0ba790fc34fb10ca445bb29f1e8d7609cd37c75dba40004523 (by decide +kernel)
private lemma c192 : SC 15291547 15447217 := ck 26 1914 0x10357cedfbb1f3c7512c6c31c7de56d60bf9b37c838d11f596b13e3a8c9a8a593dfa7d72dc8aa6c39087c12dac4e484 (by decide +kernel)
private lemma c193 : SC 15447217 15603647 := ck 40 1896 0x3538d44e29cfa91ce51ee997c3d002a8c6e3a72d6d7f8f1df9b758d6ef37f672802d8332a691063b60fbe734864fc7320a5aadb5dc9 (by decide +kernel)
private lemma c194 : SC 15603647 15761197 := ck 26 1932 0xfad3555f4cc80afd9442a976210af327b5967265a0f511c16e46ff6976d5d609d7c6470d9e2171961d9b2689fdcf22 (by decide +kernel)
private lemma c195 : SC 15761197 15919313 := ck 31 1932 0x1185e8fefdc74aa0f470c1fe9cc01c04f176cc8cb306d6068d14dabf8efddd7855b751ab195a8ed2b38517bb329049f6a890 (by decide +kernel)
private lemma c196 : SC 15919313 16078129 := ck 34 1938 0x75e6ebbbb79147dccd40783856c95dd2ed2f6508c242adeef4c09d0d0ef7da2b13570126e5a0ed6a809ccead3ced2d8df03f4a (by decide +kernel)
private lemma c197 : SC 16078129 16237657 := ck 47 1920 0x11fdf95007f3b2ee3307742e05620fba3001a65e3e483af71790bf535070017bb154cf1f998bfb6e9de7184043204f7ed8893a4ffa8ad9f4 (by decide +kernel)
private lemma c198 : SC 16237657 16398139 := ck 32 1960 0xe6bd1e7ff997ff1cf2dfb6391ae7bce5b9ebd5d6ce324b66f6c82f5e537ae5695b7236e6da565396acf99e5e75ceb38d6707 (by decide +kernel)
private lemma c199 : SC 16398139 16559447 := ck 38 1960 0xd13dedf87071534759d15a85ff3ebc668c58b7c15cdab1f0d6f28cec381966238327908ff7cc73444ca4e665d315459fe326b3dbe (by decide +kernel)
private lemma c200 : SC 16559447 16721449 := ck 36 1972 0x3042966e96126afc514e0162d5ea71fb7e64d5b8169d8f7b6b859f542eace9a317131a61b46f1c360fdb8a7ad6132ccf370759f5 (by decide +kernel)
private lemma c201 : SC 16721449 16884319 := ck 25 2006 0x3ea2ed8a6cd1a51e33fb3d7480be0115cc8b579a103a99ebb090589b5f4b3ae63448d906e4bc440c3320cf31c29eb (by decide +kernel)
private lemma c202 : SC 16884319 17047907 := ck 31 2004 0x13da1f20e03544a75c280c4ff35cc4560298366cdffdaaf7b3981a5f657c4b04c60c838a530824234d44e156b5acceeb2d56 (by decide +kernel)
private lemma c203 : SC 17047907 17212417 := ck 32 2010 0x67f74f6fdede69cbb7bef57fddf3db66fbecaf37de2b2de378e539bdeb19ec2aeceb91d9e99d4e4bc49f2c5b56d03382d73b (by decide +kernel)
private lemma c204 : SC 17212417 17377729 := ck 34 2018 0x7bf66df482e872b8fce4c976005a289b0421c265b2f42221f50e72cad080bd0a738270bd54d715e889d24a48c113b86d6fc237 (by decide +kernel)
private lemma c205 : SC 17377729 17543683 := ck 37 2022 0x19903052b5bd3102364a927e6402743f29f64c43bd4528786e4211fe898aa3f87aa9d921b3ce5420ddfabb7aa322f5cefa5756a51 (by decide +kernel)
private lemma c206 : SC 17543683 17710613 := ck 56 1992 0x15e8adf3dd36c09b808bee5857f5818ad110c5fd70fd164c8c671387bb79334e2bdbaa86e10123e90b22973082abe8e19e9de971e6ef1561c1cc8 (by decide +kernel)
private lemma c207 : SC 17710613 17878109 := ck 31 2052 0xf96154c5b8b91f7a1b4022fbd7e6b3bfb8c26cf89d836726db51cb20edbfa4f0c340a4ee175514c754483d14ea1d3265ee6 (by decide +kernel)
private lemma c208 : SC 17878109 18046411 := ck 31 2058 0x7a6bcc18f91806d62706bfcceb252060c70ae44289309852f05849a9957646fa90a5f70cb39db2a2fb0c7cea1bdbb6d213 (by decide +kernel)
private lemma c209 : SC 18046411 18215513 := ck 46 2040 0x3aab6fa8c90a093da00d9c37118c5f6777b274445dfe1134e5d4476dfc42f06b097d2d24b5cf3cfeeb9c795db536a7e99e0d98d940fcead (by decide +kernel)
private lemma c210 : SC 18215513 18385481 := ck 30 2082 0x11311730da5d43a186e529cf25714c256b5160351c0c48a4647fb911d779d32689e8e9c7e351c3b42573a82df7e895697c0 (by decide +kernel)
private lemma c211 : SC 18385481 18556207 := ck 39 2076 0x48f743cd16ee076be54d9927cd6b4d374cbe02ebae4e7e54a6d5a4f6ec31ed6420b07fef2d18bce8e41003fa9804bf928dff78a485 (by decide +kernel)
private lemma c212 : SC 18556207 18727739 := ck 28 2106 0x119bd9f9572b017f2fc8be5bfa101d1bbcf3f3c6d85cbcde8faa35e6ad96850a38d78c82e90ae1dbca1be391f10030e27 (by decide +kernel)
private lemma c213 : SC 18727739 18899999 := ck 35 2104 0x4a22059b2b699a74b274009113474461a423b91ead79ea164ec0887f902793d48e0cd9e04e5c3f93100d9544d73b682608e7db4 (by decide +kernel)
private lemma c214 : SC 18899999 19073083 := ck 41 2102 0x1383db48a0b319319966b6ed5f0e8213ec37229e7c3c07d44ef7f119b8e351466a095de61348f1ce9f620fd1dbaef000ffc0a8a29c36 (by decide +kernel)
private lemma c215 : SC 19073083 19247047 := ck 40 2112 0x35f9d5c2680d4538ac62988fc727559f9bede693c0e673d1f8ef73c780ed02fc2697071c3047a76cd3bfb5626d8128fd8050f1829ad (by decide +kernel)
private lemma c216 : SC 19247047 19421863 := ck 41 2122 0x16830abcc2055131e9bad26a25165ef6a022d983601972563e81e8286f44525d84fa19713d81f9b7da5a8bf8093d700f070be5a7a920 (by decide +kernel)
private lemma c217 : SC 19421863 19597421 := ck 43 2128 0x449ccb0a96cfc53433cb80dda9a72f69701fd7b60d47d073efed514816ea443771a6dad8bec8cfdaad83195e4e038cfee0025c70d9c45 (by decide +kernel)
private lemma c218 : SC 19597421 19773863 := ck 34 2154 0x7ebb6390d443a8ef95040acbc6028515478ef0bf31266fe02e978a737acb91cc646c11ad2019e7f6028e303c7ffc6adcac5caf (by decide +kernel)
private lemma c219 : SC 19773863 19950977 := ck 37 2160 0xb6d50eb2b30eb81f894a298e0931f3ab15bad5f6ad74fe9065eb5c03b5d034f718bf244521c528bd374743b98727584a162b0979 (by decide +kernel)
private lemma c220 : SC 19950977 20128837 := ck 38 2166 0xe1ab53b5658426647da55e92ad49e0c8e9190ca023cd0986e7cc4c1466727d7c750c59a943666d3e97f294f815f15d36508bcbd6c (by decide +kernel)
private lemma c221 : SC 20128837 20307467 := ck 80 2092 0x2bcbd220e3d7e378881e8ac0e8066bfe2fc98ab66143b62415920026a66df9a875c918d90e96e70f6247b53de57ddb5014ddaf189c93af5451fcb2a92e6459b (by decide +kernel)
private lemma c222 : SC 20307467 20486957 := ck 29 2206 0x10fec85e866fc8040387aea1824d25bffe839a5e1813a53abb4d352342286b1d452af7595b37efdd9e70dcd5d6f508289d (by decide +kernel)
private lemma c223 : SC 20486957 20667377 := ck 33 2208 0xa9d353252669b888aef91dcf78d1e20c4cd297dcbd8600b4a74b5092d06f720d4a3a437d69f608df6a7fbd4d0f0113a9112c2 (by decide +kernel)
private lemma c224 : SC 20667377 20848381 := ck 34 2216 0x7098229b14fe0d883b01a6d6b969eb76e2840712a33fa44926498cd8421bcc05d9cffd515701c996fd79ebfdcae548ba44654e (by decide +kernel)
private lemma c225 : SC 20848381 21030199 := ck 37 2220 0x1afb7f0ef3884ab9bdbb3d145e58794a0967d97a803af50120f8c3b03860d861993d89340b279f3cf843d9fd0636b9e170664e645 (by decide +kernel)
private lemma c226 : SC 21030199 21212629 := ck 41 2222 0x153ce9de92be76d2f4cdeebbde9b2a347318950f7931bbb2e47c0cf460fd0f29e3837be6fa09b6817d9bb0f122fca4c46316bb00aa07 (by decide +kernel)
private lemma c227 : SC 21212629 21396083 := ck 46 2220 0x3ad7555272aaf8e4c89c84fe6aa04c38a534a39218e1f9cee094857797fdcf460f2eae3922ad274fa6b3780c551e430271804973ac9c36d (by decide +kernel)
private lemma c228 : SC 21396083 21580303 := ck 33 2254 0xaa2bbabf9a62bb802aa6dea34e62e6d8dc6c4e0907c06808f6f66b36ba6ccec7d4b572ea25784cb561bdc5eed7e2cb1d404fe (by decide +kernel)
private lemma c229 : SC 21580303 21765329 := ck 38 2256 0xd7ad2e68089f975e3c0d7687bdc31317e75395d30b2febae6bf4497904f3264d1ac6514568a265e0b7b479aa04b1e204412d8c9a2 (by decide +kernel)
private lemma c230 : SC 21765329 21951121 := ck 31 2280 0x535c85f58ad64eaa3d5312db90d65efbf1b6b1d6e7c9250d7f79dbc3e0999b64749c58c1b3cfa309b41e054a9ad1bfba2e8 (by decide +kernel)
private lemma c231 : SC 21951121 22137691 := ck 33 2286 0x8ce9a6b79042a9e71aea566910c002523b1b7d9a8d448aa14f5630976cbb25d154ed871c26938d7dee50f9301706aa7113a75 (by decide +kernel)
private lemma c232 : SC 22137691 22325161 := ck 34 2296 0x64e298f920565534132e84b0d28f4dfa8a5238966d6717293113fb40a24717c181a0842188aa092c821e9670828192ccb729d7 (by decide +kernel)
private lemma c233 : SC 22325161 22513511 := ck 46 2280 0x35f4661e9cb2f0a25ea207aa4051817d0c31c302bf6203591212ff02f65dcecef2d6a79e13e679cfc067485c17025584380982e419269fb (by decide +kernel)
private lemma c234 : SC 22513511 22702657 := ck 35 2310 0x3bd1f8ede19ac28147f93200e37c412918a448e512aa89cf1c8a459dd5028055c65040ab46ed481d032f8b750d08ae37aa03aa7 (by decide +kernel)
private lemma c235 : SC 22702657 22892423 := ck 27 2340 0x147af559b6a9cf4a34898000e3e3fe962b78594ca77eadfd2cf76ae7be1fba73b52417ebcbf5f6ae41ec1c267f772cd7 (by decide +kernel)
private lemma c236 : SC 22892423 23083097 := ck 40 2322 0x31ca522be28d3d88f620abb187bc75db568194b097a9c2c0f5ffbfcd8a30ffbe453bee9fa3af446ede01fc58d66bd5cebc214eec971 (by decide +kernel)
private lemma c237 : SC 23083097 23274737 := ck 24 2364 0x5293e986e50815589cb11a3b09b15420580dfd472150e4db2277cae8d7c6d9a37667110b933ebaa26b49928c7203 (by decide +kernel)
private lemma c238 : SC 23274737 23466943 := ck 35 2352 0x350008c4a6a69c35e5cf058f48b4240a8fdb6e28d397db3c5b8c654aa9e21b4ee8d2651d593791a8a0e447d786403310f8d0b75 (by decide +kernel)
private lemma c239 : SC 23466943 23659843 := ck 37 2358 0x15268150aee5ca02e41ece9e3867bb52ab7f83d7b74c1b1dca625296b135cf7bee6dcbeb8fed4c82bfeefb1606892dd013630cbda (by decide +kernel)
private lemma c240 : SC 23659843 23853793 := ck 29 2382 0x1adf46a2a9824c6864e8c93532452be2eee0d3df0ef4f2070e9dc27aefcbbf9ff91484405038f32431c15c7ae8f08cec7 (by decide +kernel)
private lemma c241 : SC 23853793 24048389 := ck 37 2378 0x15c10eb212907c23a4138562deb1bf7c2feb817453e0717e6937410f3f66dcebdd85731c92279b937892cf1d77c31a602dab350f6 (by decide +kernel)
private lemma c242 : SC 24048389 24243763 := ck 46 2370 0x36920730d71abe1b4183524063dd82fa04bfb84e6af4f77d7e6d2ec6b551caef71fcf5129e68e49258f487e82a5c077b998e5ceae665bab (by decide +kernel)
private lemma c243 : SC 24243763 24439913 := ck 27 2418 0x110042b97f545e579299c796cf1d20f31349470e9b3bc65706f29f7bb3e79b6aeeebbe4d276241add10445b23fcb215b (by decide +kernel)
private lemma c244 : SC 24439913 24636827 := ck 34 2414 0x7ac046ba7c9c1568c079079640cfb7413340be29693ed410bbac98221ce774f5325c97880ff9e92fb6c3aa351af62332f683b8 (by decide +kernel)
private lemma c245 : SC 24636827 24834647 := ck 58 2376 0x1110a62aa40d8ba7e99a76fc0189a620923c48a2a34257a83edd3f92ab6e1f8c183d6737fdb68e85510863c846005da8bac6500e107db315e0ae3b (by decide +kernel)
private lemma c246 : SC 24834647 25033357 := ck 27 2448 0xf8a38d88f58bb10e277dcf469aa505d230b7a6eebc677811f68b6f832fe8c08647acc8c6ec3198024394e42ac2fb0c7 (by decide +kernel)
private lemma c247 : SC 25033357 25232677 := ck 32 2448 0xf7fbcd7f77b239de63d5ee33af4b1bcfb7beb2b6d05948574caf2b2d6391a9ab2e6f177edecc43598ab17b576b56ca09cb58 (by decide +kernel)
private lemma c248 : SC 25232677 25432843 := ck 40 2442 0x2567ec836331839358e70d8588c39067297b17a2d66a59e998d503a708e5eb67a8c17efbe0c11a0a2975b073cda636dc2e233798e08 (by decide +kernel)
private lemma c249 : SC 25432843 25633879 := ck 30 2472 0x164b691ef6c9453d2d736a64d793284f408d32e79aa47b461ef22519f376122f18055ae5357864684ad6eaf1b5f09f231f0 (by decide +kernel)
private lemma c250 : SC 25633879 25835437 := ck 46 2448 0x28db8bc35cc158ee30483bad11ebcaf29a210876b7dcbca1c1f9a5f709765e9bdf4e686b058f52101dce019131a3e202d8a116dae4a9ff9 (by decide +kernel)
private lemma c251 : SC 25835437 26037943 := ck 37 2478 0x194eaac38c0868d5d72dee7be591cf8a1c2093dce12f08402fabc58ec5cab7f4e4745da5503ebb120722000a104fa73c5b206b081 (by decide +kernel)
private lemma c252 : SC 26037943 26241521 := ck 27 2508 0xe9719267791734afea93e06a31741dd3fa659c2d44a4c28042423f630382f3bc7e00b6ba5782ea8e731c0e0ba349c03 (by decide +kernel)
private lemma c253 : SC 26241521 26445877 := ck 27 2516 0x14ce543c7f77abe1a4f14f7089248e3a2164494a8796801ab18ac8acbbd8f490021973ec9eb00583a3d02ca7837d7cd4 (by decide +kernel)
private lemma c254 : SC 26445877 26650649 := ck 32 2516 0x833effedbd6239e9f9df8f4df46f9dbeedac473bbebb6f7361f74f1eebb8b0fb9d5357ad81c70b5ac4f749eef3ad272cee71 (by decide +kernel)
private lemma c255 : SC 26650649 26856257 := ck 40 2510 0x3081810142827cc138e31960d256b1814ae0a3b3d8d8a7eb409bf01b270a2fdfaef984d2f2234f76e05b3737b8a82513775a99398ed (by decide +kernel)
private lemma c256 : SC 26856257 27062809 := ck 43 2514 0x3fc8d740a8b845754a61ea6bcc4d6534c3df408e6e52f49107d988ed0d80113ecfeaedf47e3149f5b00e604048ba6aa7433e64933e038 (by decide +kernel)
private lemma c257 : SC 27062809 27270137 := ck 36 2540 0x2bb5cfb9440a38110565a7ec6be6bfc0c797d2be993175637d921bd1c2a40579d9cb5178b71412dcd5dce42de49a1e803730d9b5 (by decide +kernel)
private lemma c258 : SC 27270137 27478163 := ck 39 2544 0x713045b9c6900b2ad7f2b94a9706c2e9138db001c638f110fafc4868ef650ce67d39d99ca27bac56a12853fd6e4ee7c11573bd3e87 (by decide +kernel)
private lemma c259 : SC 27478163 27687103 := ck 40 2550 0x2d66ba382f35db5a42e838b1b15c9aeadeb43babdaca23c7e08adf8419584075cdd34ea771d509259ba5f2ca100085ec6baa9172e96 (by decide +kernel)
private lemma c260 : SC 27687103 27896689 := ck 49 2544 0x154594dd2624bbbaa2158b9b7b1b257397b0ba07b01ac833c726155a8d306011eb7a8747c48750ef1c3da9d6d6d80ea5e1dba9c01cef14da9 (by decide +kernel)
private lemma c261 : SC 27896689 28107349 := ck 43 2566 0x430bd4508ce7849316ab11c99455ca4290d63f5186f7f3cbf5000739d7d2e595cfd7f17b40730c875e876495ad7035ed49974f102691c (by decide +kernel)
private lemma c262 : SC 28107349 28318441 := ck 44 2574 0xfcbfb6cfdeeb1a1486b5b4fc10517680f614e5686eea8c660e6b3c7c73cb05075ebdbc0f52ca25f99d2dc0c4aa9a4b484d62a48d2d0e5 (by decide +kernel)
private lemma c263 : SC 28318441 28530479 := ck 38 2594 0xd18cbf27678699015c8812391b201e908b5a2339218abd366b47d9db9415b66bb082dcef076f41a8ef1b96036c8a3279fa6334aad (by decide +kernel)
private lemma c264 : SC 28530479 28743203 := ck 53 2574 0x4853c7fc5b651d70aba6eccda272022d7c3068a602c822c37ad934201ac59bb1d205836eeed04ccd0ce3b7ee67b9b5ca3b6e2df93c2d4058a4a (by decide +kernel)
private lemma c265 : SC 28743203 28956887 := ck 33 2624 0xb3d97f281fd1aeb8be968e5460e01391d7674ce4c936d78f9638406e6adb0ebf5a905fee689d9a3eff1318256c3e1d3c48efa (by decide +kernel)
private lemma c266 : SC 28956887 29171267 := ck 40 2622 0x346a3afd4d5fa5f2ef09e010c55ab06234c3b9774a444a2eeb7332ba5642ee055dbe32e94f8f5421cbc8c239352e3aa2707091c18f3 (by decide +kernel)
private lemma c267 : SC 29171267 29386561 := ck 26 2658 0xe26b33a34cc2c5d999e57acc3e3e43a7e8a9f78bc7bb249d485f67a9e4c4d19392b5a9fede9284286e0b7f409d6fe1 (by decide +kernel)
private lemma c268 : SC 29386561 29602501 := ck 32 2656 0xd3716faedfc7fbeb3b19829dbd73747db373e7d1f7339ecf38cf3b9deb776d9fc5cb4fcf17cddec0b375b4575694c5986c90 (by decide +kernel)
private lemma c269 : SC 29602501 29819527 := ck 24 2682 0x3b58cd6b19fe3a017b399f95f1f07dc55c939b50953985abb5ac805adb57fe2d678a284460c2510f6827c2826f1c (by decide +kernel)
private lemma c270 : SC 29819527 30037219 := ck 34 2672 0x68b762ff4afdbd68994faf6d76f5ed666601d47ddb825436799f5607a7bd8ed02b295fe0edd655fc0bc1fdb538b118c2ac21d6 (by decide +kernel)
private lemma c271 : SC 30037219 30255647 := ck 31 2688 0xc4a496c1c2a146abd6565a4a476f02317298d7781f3a16fdcffbdc6fb90d9bb4e2e2ffa4eb4f489d65ca5632257e82770d8 (by decide +kernel)
private lemma c272 : SC 30255647 30474751 := ck 39 2682 0x3948aa39abbdbedebe62c1cd3f850a6ee54fa7f3dede84ace6836f6a4008d4dfc50b0a658ef81ba95686b0fa47cc05f66935188940 (by decide +kernel)
private lemma c273 : SC 30474751 30694841 := ck 42 2688 0xa6b096f76fb43996a71fe918a83d5841855291e51363c23e6ff4a7cc61536f0eaa48cfb4b8e0f25952f9ce8cd521a7604bc23384ff00 (by decide +kernel)
private lemma c274 : SC 30694841 30915671 := ck 43 2694 0x36056e954d425760458326d81dc31468c1df50a1d852ac4030f8a3a5ca70cb2254496ea1272153d37a7e3bc379e5bf77fb464b347f98f (by decide +kernel)
private lemma c275 : SC 30915671 31137137 := ck 35 2720 0x51144232728aeb4519a444fca09bf23c3f09d192f0287b4c326d32abb6cda286d34a5294358044f6a7cbe28e358dc90496918d3 (by decide +kernel)
private lemma c276 : SC 31137137 31359499 := ck 32 2736 0xb5fdbf97f2c76bf4de0f8e3d3daf94c670be6f72deb798cb0a64669df655cde5cd737495817c627bad6e7ad337ceefbc674a (by decide +kernel)
private lemma c277 : SC 31359499 31582847 := ck 27 2756 0xb91ca71f615a1fc9349033e5c69d3d820b7dee1b6b34fbad42311b66352982bb7d9ae8790657a414d486c5256e4005e (by decide +kernel)
private lemma c278 : SC 31582847 31807019 := ck 27 2766 0x10f148895668358651b87e39d4a8fd618de62084c7df2e3dd77464dc73131a9664d750713e66dd3374d19abeea9c2c5a (by decide +kernel)
private lemma c279 : SC 31807019 32031737 := ck 28 2772 0x12b7c24e90cf872b8131227054a3dd4c1961ead91047705bba99ca0622279d4623a15f8b56f4e8f37d2871ba88cb2e90f (by decide +kernel)
private lemma c280 : SC 32031737 32257171 := ck 35 2770 0x50595a4df020ea5d99b56f4e6ac805db4e0ff6227d7d9fa71060b46c67f5a2f0c9fcc830a64d80f1d61c4553144acf80db32913 (by decide +kernel)
private lemma c281 : SC 32257171 32483599 := ck 28 2794 0x16ff91873fe96d72a56810dc915ee2a80e9d0f09b8bb51df7cc645360e3263c0e5b548a0790957c4123877733a6fd671a (by decide +kernel)
private lemma c282 : SC 32483599 32710861 := ck 35 2790 0x511684d421b325e40809d2207be5df3a6a480411c9af2195ea3144b022bc84705eba98234b26c013378e747437f48c05a3768cf (by decide +kernel)
private lemma c283 : SC 32710861 32938613 := ck 37 2796 0x167cb9d962ef9baac0777af434cfb6f98cf9d3e6fa22972e3a55d88b83ea677533d193399cb40c5b857d3828079002223268fc6d8 (by decide +kernel)
private lemma c284 : SC 32938613 33167297 := ck 38 2800 0x9b80265728f4c9bd12bf52d60bedb24810fe6d27e4ec956d1760432224e1a3b7cbfbc1a4b775f6e3dce63295863dcbf898e923a9b (by decide +kernel)
private lemma c285 : SC 33167297 33396833 := ck 53 2784 0x48546e39d49589670352672b5b95de8bae9f6afddef303d200d17415320fd90c45ec555295ae9b916a58d3241fbe41bd50c1257c6221b9e371c (by decide +kernel)
private lemma c286 : SC 33396833 33627103 := ck 41 2818 0x1720dc586094b9b870dde9dcc3e420038687145479829548df970644e55a37d714675abe764a147329bb2a9184f80ea2d2a2b63a1b8f (by decide +kernel)
private lemma c287 : SC 33627103 33858241 := ck 35 2838 0x4768dc3bcb3b9cffa46acbf6854559b5351a77519b2d66f4a55e73be6f57b8a0c33c7d202b5f80fad0eeffdff4373e681918979 (by decide +kernel)
private lemma c288 : SC 33858241 34090417 := ck 26 2868 0xa76e8b5576e2b9512b15a1d17069bcbed829c23e4b214da755679841e91c4c39f050bc6ad9c22946df85db51899e57 (by decide +kernel)
private lemma c289 : SC 34090417 34323287 := ck 37 2856 0x16a3ba191f6dfca1bcd44a4b86697de8045dcfd4966693f1796493082a219aeb9ee50576ffd424f8873c5ae7e9b1c8893c77ab47b (by decide +kernel)
private lemma c290 : SC 34323287 34556737 := ck 37 2866 0x17e2ca8aeab0430120e78664145b678c00a0bdfb84ffd21f6371620ada05e3754457a9328c1fe1f51782bf6dcaef7ef7c1bc50559 (by decide +kernel)
private lemma c291 : SC 34556737 34791077 := ck 28 2892 0x1731ceaabbe783e42434cd2dffaf363a2c8f56f8e500510e9486fe3841d96bbdbceca3449398b3b1bc32a6916588ebf70 (by decide +kernel)
private lemma c292 : SC 34791077 35026247 := ck 53 2854 0x24b9fa7f7be6c68a1643fe02a6b3866c6de82ea2e891d42500883dec9cd3cba9449f5576b64052a30497dab452042dbc5b1340e3530fea9aacd (by decide +kernel)
private lemma c293 : SC 35026247 35262137 := ck 40 2890 0x22aaebb9d91f20b7105b9d20275b84c31edd5ba04b5ca791feaa5a36656a529b1b49924e8947061678bbd370d60bc172488e6b4f908 (by decide +kernel)
private lemma c294 : SC 35262137 35498899 := ck 38 2904 0xe0f88bdf3318b34573616f5d8cb98c4a4c029ce3d9fe94ee67dfb0c415eca5eaa80f7ddb69cfedf576ab3b6402085ca109ce400e3 (by decide +kernel)
private lemma c295 : SC 35498899 35736479 := ck 37 2916 0x180b7ae925962ceb7c5a0e8b04e4a7a8102ae5ca3cc30e7e61f892e024d366a331d2ad882a0b26a17f8b56ad7034807bfbf16e612 (by decide +kernel)
private lemma c296 : SC 35736479 35974817 := ck 29 2940 0xcddd46efab81a9fe376f72ff183c1e00ecc72ad10463c101e2ace37d4cd9255a6c62cc8e92013cdd4daa4221b6b17de8d (by decide +kernel)
private lemma c297 : SC 35974817 36214039 := ck 35 2938 0x5125a69a896ace9a71b3e9d7fbffa8a566b10edc217600efcd98ae38c736c323bff825b477ce3715a71756781bf673398f52661 (by decide +kernel)
private lemma c298 : SC 36214039 36453871 := ck 37 2946 0x18d386f428fa628bb185607a1761ed461a1fedb582461a7339f004c7a557b11cd4c9eadaeb631ba3439c0508278531eebc5fcf368 (by decide +kernel)
private lemma c299 : SC 36453871 36694501 := ck 35 2958 0x1fb8420039a27f7fb8660663b6eb8ffcbf30735fe74a34dc913f60937fb2fe843c99f30ec0eb6f4b977b4f2e1cfb2d6f7834939 (by decide +kernel)
private lemma c300 : SC 36694501 36936217 := ck 34 2970 0x7f5da05f94f5c2baf5e22c567770392ce192b31d35d4c38a52ac4abd4cb954b13d1cb1e58d5c663d4d240099c5a434ff521e32 (by decide +kernel)
private lemma c301 : SC 36936217 37178521 := ck 55 2940 0x4731a338a2116996d8b044121eb87468f3585ff00cec40028a45fdf9ea1fe060ed56b3cb98bc9591510895ec4d1e9eafbc47265f823fc6f6beea (by decide +kernel)
private lemma c302 : SC 37178521 37421543 := ck 46 2964 0x2d9adc5e3347fea87d62531e3092afb536e2996860319698b93c3c72f5d489740dc1a3cb54a314f31e26047ceea63ae378d3c123ba20f06 (by decide +kernel)
private lemma c303 : SC 37421543 37665281 := ck 34 3002 0x3242b6f9dcfc02f191e0861ecab99612f4f74a340208a0da1440ad47e9bdcc38eb448f673c15756e9e87d13e7986804ffeb46c (by decide +kernel)
private lemma c304 : SC 37665281 37909951 := ck 42 2994 0x9ebf9454c5885d2ba3a81af24b993f49ccdeabd96369422758f1e57d4f586121371be3ff1942b4f3f1e0328cf00c345d7b19263a2ea1 (by decide +kernel)
private lemma c305 : SC 37909951 38155357 := ck 50 2990 0xa666af4dbdb86f177e4f4055941169edbb96dd7057ddcaaa219f6620a5fa82b3d7aa359b8dd35bb51bf50c355194ad86493284deeab735edb (by decide +kernel)
private lemma c306 : SC 38155357 38401613 := ck 31 3036 0x135e14c3e7b43bfc6781afb190014e21fddd6f879f8eb14f6b62d87dc5b1c7d77712f3b25fe538a0dd26d6a2e7d230a71f7a (by decide +kernel)
private lemma c307 : SC 38401613 38648747 := ck 35 3036 0x4bd7f14ae182851eaaf6b31926b65e6ba686ecb11e7b2170120da028e0af6272ceabda776c744474e9562e8a824538d0e7ae0ab (by decide +kernel)
private lemma c308 : SC 38648747 38896267 := ck 50 3018 0x85a65703d984b04d1d2a9e1ac9b295e37801dd1fc3c9ee998cd25c432038e6ac075c9990eb1cc2dc9aa0af91509f8d1cbb57aacee3a5fb823 (by decide +kernel)
private lemma c309 : SC 38896267 39144991 := ck 31 3066 0x1016995d67ac60cc872bb3ea8c70212e8c390e929d4f007d12dac2e7c2f32a90e7646a268b543a2f0f9b6473dcdb5d55baee (by decide +kernel)
private lemma c310 : SC 39144991 39394339 := ck 40 3058 0x3322acf263517efc3124d197ccfcc71ac0c2a04bb80d1e4de4b294915f4a71ca405b89ac7725145981fc40a34b1b0bcaea4ded31932 (by decide +kernel)
private lemma c311 : SC 39394339 39644599 := ck 42 3064 0x96e3ed264117d5bc55cb31497ca7a128a40024fb753e338ae15355e01ea44dc541666259fef8625db31d1097ad29f821b55af8716b31 (by decide +kernel)
private lemma c312 : SC 39644599 39895783 := ck 41 3076 0x14c21f6ebb554f117cf9526a02ef810f82ef40dab2070253b8f4f48cefaac6fa05cab81118936538c80dfc85669b7a3dc756ef8b17d0 (by decide +kernel)
private lemma c313 : SC 39895783 40147711 := ck 36 3096 0x2abca3149e59c50ad88549eb9e62a146593e3bcdc118a4d5d7bd83ba5d92019763fc2afc057d2d97d04e8a2b7259b32aeab271c3 (by decide +kernel)
private lemma c314 : SC 40147711 40400249 := ck 41 3094 0x1423c7235fef3dddaefa588e0d86839ec42136527a7b3e97700da7c213fd7e34e15d80f62a2e468b25b8712817d144d080392662370d (by decide +kernel)
private lemma c315 : SC 40400249 40653593 := ck 30 3128 0x14631f29510a752b05cba7bce0a69701be2054b34cf3a32dc68c6a6e0646958f09964975f2a595615ca1499a0ae265cb5d4 (by decide +kernel)
private lemma c316 : SC 40653593 40907939 := ck 31 3136 0x109df79de901ca6c719a85d6d10e6faef8a04a2be0f3fd8e69b7e63360cd136db08b6d0c9eb4d450a33653c8c207e1ff877b (by decide +kernel)
private lemma c317 : SC 40907939 41163197 := ck 29 3150 0xba1ffeaf1cfc89d2febe7590401c263f3ad7507156ba341f02109fcda3484826363af5826fc4703c76757ffc91168045 (by decide +kernel)
private lemma c318 : SC 41163197 41419043 := ck 40 3138 0x257a220a64826cda28fae46153cd643342f16345512a33776de327cddedcf1c254114d05f1f971149239124d1b06f05717b74bad58a (by decide +kernel)
private lemma c319 : SC 41419043 41675737 := ck 26 3176 0xfa49c2f9a0b40a9794d6c5294c539767f0f7373edd78fb35fc98c28f0c83a775387d1530140cfaf77a5efe1e902d8e (by decide +kernel)
private lemma c320 : SC 41675737 41933293 := ck 31 3176 0x3e0c5da56b2b5d873d4a2dd65d769cbb3c532449d192327cb8a6a90df579effc1249232449e87a4ba1c13d74442b853a97c (by decide +kernel)
private lemma c321 : SC 41933293 42191291 := ck 50 3148 0xa8de06db161ab4fcd792e2f8decfc39fb442c00088be43294bc558ec30486f277975a5437ca0f20b20947db4c8f6ef97937a80d0f41225e65 (by decide +kernel)
private lemma c322 : SC 42191291 42450271 := ck 38 3180 0xd1103b506920759f107ed6e1a7bdda111e82e284d8b63ac41cddbadf4aa85d7e7f665cc84da7989ab6951021484317f652fc7bb10 (by decide +kernel)
private lemma c323 : SC 42450271 42709867 := ck 40 3188 0x342d572fed9ff3ae7e5e40b71be7cd14bf770cc882634413752f45caf6880bfd0d252fe765c40bd24e74e4c0251af42a201ecd96735 (by decide +kernel)
private lemma c324 : SC 42709867 42970519 := ck 26 3226 0xf08ecae85e26f83d7e7f130f8ca649473480e99c1ac199a7efaae6ececaa8d7e58bae607490191497206cafd901fb7 (by decide +kernel)
private lemma c325 : SC 42970519 43231787 := ck 59 3170 0x4a935ba27fb31d03bfa239ad1e39845a0b788a33ed9d9930857d501273ae0f6f7a5c6d6c3a56357ef509333d15b6f291c37d78825bf238fbfe0548 (by decide +kernel)
private lemma c326 : SC 43231787 43494067 := ck 26 3246 0xdb1b46bc016253e641851580fa74d09936b6a14357567279ce617311b3fa97d3414a58c42c8feab7bbde473688ff00 (by decide +kernel)
private lemma c327 : SC 43494067 43756927 := ck 39 3228 0x54ac6f178c2bd344178c5d36f2248db18ed890d042556731a28c1fe1a9f71ee34b9079e135cfe32de2194e6083f3bb182ef00fa44c (by decide +kernel)
private lemma c328 : SC 43756927 44020621 := ck 48 3222 0x550879a05c7c65062afcaf69c6ca18a593486dae1746dfaa8b8fb728c7cbfe59ff72568999539edb287fda0b57377c169c97da38383663e3 (by decide +kernel)
private lemma c329 : SC 44020621 44285359 := ck 29 3270 0x18df242df7e4b8fee7a5f014f0b2ce6dc7a505368f55a5b4e266d6001df1b8d8c27b55c47f69db994fa7dfcce449e84f41 (by decide +kernel)
private lemma c330 : SC 44285359 44550799 := ck 43 3252 0x3fbd06bc6ce7f8c78c962a0a71e075256b37b3d4ffea3ec49af92b24cd0deade4c029e8f8bdbeb2fc85a64da224ef11fd5f74ece10352 (by decide +kernel)
private lemma c331 : SC 44550799 44816819 := ck 43 3262 0x1e4be1f04a5fabd148e9bd2e2dc26367ff5626bf4207ffde3d0c6151ab8f1680b0c47e0b452e5de70e790ba37159beec718174b58cc0c (by decide +kernel)
private lemma c332 : SC 44816819 45083659 := ck 53 3252 0x4b0f289d236cb05a204aee7e289e10d53d964fd43563fbf801cd1ab8f5d184569e0ffe1f8577d8c24bdd1bc7a64fac024cfa0f11284f1b16be0 (by decide +kernel)
private lemma c333 : SC 45083659 45351269 := ck 42 3282 0x8342788c414d23a210fe6d764d0bdccd885ebdc8de89bc5c429394c045cc52e3321ef33b9f561c193da829171b5505682f9431b1ac26 (by decide +kernel)
private lemma c334 : SC 45351269 45619549 := ck 61 3254 0x4dcd837d57218a98c8b900b45424df676e03ffc45476d7cb8e4cbe136d5e83bf7e22c09763fabe9589d252dea5b6e18814fbee7e035e7d9445f734c (by decide +kernel)
private lemma c335 : SC 45619549 45888877 := ck 39 3310 0x6e7ac577b11604de624d6cc18d8edff5a2ad85c1961cfdd98bef3da4cb843d17955f7a51b4643103280a66f69fd2ba93cafd6b9382 (by decide +kernel)
private lemma c336 : SC 45888877 46159073 := ck 40 3318 0x3553ce3390bf6582e0073a9167e948376b03650aa425d9e3582515907db8422a515497a5ec9df3f5bd69f0cef086dba0dcb9f9e6361 (by decide +kernel)
private lemma c337 : SC 46159073 46429781 := ck 44 3320 0x1918d54a0f23060b791527826c8a94e59396e245d56ce1c6937ee0f1e989a7cf0f390e713d9d50e5b78f56ca6fd95718d98f0086d48946 (by decide +kernel)
private lemma c338 : SC 46429781 46701727 := ck 30 3358 0x14e38558462d81652345bad37136ef1d8bc3331a91bb7e590ada9b310e76e858873dca9068c8419bf0976cc0181539293b2 (by decide +kernel)
private lemma c339 : SC 46701727 46974359 := ck 34 3360 0x74762baf6dc2e01f607afeff6b6daef8f7e69bff4a691dfcd85d522453f829c5099ee6e4fdb8b09ef1d86a05e44497f0857b39 (by decide +kernel)
private lemma c340 : SC 46974359 47247659 := ck 43 3350 0x3315a14adb815b9dedb11dc4e5f8e72ec20830517341f079d41ca4cb0f83c45a2bdc0172ea56c159b4ac53dda55cd01e57b57ee43f42a (by decide +kernel)
private lemma c341 : SC 47247659 47521753 := ck 43 3360 0x448ea2a6dc3ac43cd2714a750eeaa3ba2767a27fba1272817922cc7d8fdd980c83525fd93fa056650e983686828788c9b6cb8a6611ac3 (by decide +kernel)
private lemma c342 : SC 47521753 47796709 := ck 35 3386 0x309f362e37d8a14595183ae65e1b2764d6f64f64dc6b326a5d8c512ca9837a6120a376a226867ea024a18c0415ba7b3db66eafe (by decide +kernel)
private lemma c343 : SC 47796709 48072443 := ck 37 3392 0x18013f10c77e406a7aae429191ddf4a08f85a5204874066fb99c03c7cad5a0e569397217631779a2e69c967862e752aee6be4d13f (by decide +kernel)
private lemma c344 : SC 48072443 48349031 := ck 31 3416 0x12adc74eb299bde01b1d08f6126503799841465f8ee2560d5caf40d4808e6e4ff896092acb2c6f73719feb5114c4f6672272 (by decide +kernel)
private lemma c345 : SC 48349031 48626327 := ck 35 3418 0x433cf2dabd55c8ea315a2e9a64491f414ed06f96b89605599612dda5abc51bde3f118a01c4daa9e4778e9323636c636e5a46e16 (by decide +kernel)
private lemma c346 : SC 48626327 48904441 := ck 36 3424 0x2c31f1355bc1dc5f212fa6df04e9740a4de99f353ffa82041819e3a70be5b1631579e326959c5e40bd7abed5b3fae0e745c536d0 (by decide +kernel)
private lemma c347 : SC 48904441 49183493 := ck 29 3448 0x185c52be8b9c78a0174c354b3e9f7009e5ab04176e28729567e3d267d51ab87555465ead02c65f90feaf7d1cb446a5cd12 (by decide +kernel)
private lemma c348 : SC 49183493 49463207 := ck 40 3438 0x35def8f384f113ec320e80e0884ce28fda7912aba06330b4e8b6f649f131ae3f18a48b2ff8a2277c4ebd7f01e4a3a27d643a8ee6719 (by decide +kernel)
private lemma c349 : SC 49463207 49743599 := ck 46 3434 0x25241fdcd817c37f82c0e78e256d6e9a086d16e9cbcf29927fa1a1b75a4060de76f3755e325c73cc9769fe67096f74de0622e48ac401f29 (by decide +kernel)
private lemma c350 : SC 49743599 50024939 := ck 40 3456 0x34a058ece1f5d503576e8650c745bddb6586c85353d87128a56aeb60f07d9d86341ce07e49186e0583981586c8a5341ac964fa87f3a (by decide +kernel)
private lemma c351 : SC 50024939 50306953 := ck 38 3470 0x5fc33c0991b1ecf342dd0580e3596ac037e365113ec3dfac082ea5abc72adcd6eca7754ea57d5186468ddbee9cde1761ddf5282cc (by decide +kernel)
private lemma c352 : SC 50306953 50589703 := ck 44 3466 0xc2de31438fe8be0a4b8b337c917de9ca9cfb8e542f41487800cd411aaa07ba60c6d35bbb11e3bfb85bc236d21dd4d23bd9d906e1e1dea (by decide +kernel)
private lemma c353 : SC 50589703 50873371 := ck 29 3508 0x1729c76508723a34c39a6ae32033175d01f293e213a1c0ea67e91d1097e137b07353adcdcd8757955cd1a2f75ea695a882 (by decide +kernel)
private lemma c354 : SC 50873371 51157739 := ck 41 3494 0x16592a01bd6abd6c5ac3c7d7c0a0d63ef338128c395af0d62f4d06051901feedecb8dd4636ba0444b34a612d83628ed369deb9947158 (by decide +kernel)
private lemma c355 : SC 51157739 51442997 := ck 33 3522 0xbb5f29011f2760396a1ab49a6b29d7aec285b948b5ee866173bb6638cabf8d06e3598b6901d56cf2824b0c1237951497e6d15 (by decide +kernel)
private lemma c356 : SC 51442997 51729101 := ck 24 3548 0x6dc5eec58e1e4857a3b6ea6cdf4c82942aab4b13844c552475ea5e6faba3001938b37beb98a84e91b30169b4265a (by decide +kernel)
private lemma c357 : SC 51729101 52015849 := ck 60 3486 0x168d78d8b4f7b6c07ff64abe4fec657416be62e6e81ab2947ba1e640a6662681c0af52242de867eaeb390d3f5031bf2a6b41ceea7a1837ab83ff23b (by decide +kernel)
private lemma c358 : SC 52015849 52303513 := ck 43 3530 0x217a6b00b4033e83f9bc5e267a5f73ba22f94bb8f5db297acb7e31cac174f1eb5f1638c147bdf0fe229cf44b934f7f9fd57cf998b5f26 (by decide +kernel)
private lemma c359 : SC 52303513 52592011 := ck 30 3566 0x175ba17d13b330af59d284258a3fc522b2cd8fb60f538e34dd0b1ff591ad6fbd648943a5cf8310da02e510be83a90d1c3ba (by decide +kernel)
private lemma c360 : SC 52592011 52881391 := ck 33 3570 0x91b3689ec122129ac1e594b3112f959be3c2f20d2156ac9a31b2f19a10c913fef5202f6763ba98adfd5c4392e0cf7f38932a2 (by decide +kernel)
private lemma c361 : SC 52881391 53171023 := ck 62 3520 0x128e8bc27c93fe10e0a44b9d39bd7d861e6dd5e49a348eee304e9612cec6055002aec81177bbf8ab5f6871efb698b313dcb96726059f869d236a2d12 (by decide +kernel)
private lemma c362 : SC 53171023 53462053 := ck 28 3600 0x15d8dc35bc5283d718cf7f1c540aa44e9613ae6ae661e89fcbd9c52003198f0a93135520367187fd6601f429aa69562c2 (by decide +kernel)
private lemma c363 : SC 53462053 53753839 := ck 54 3558 0xfe4b4eff1635069e6f14ad1d1bbca0c04d13838827b9e3cfc626c067d51c1aa8b8a73812697a877d55eae2db6bd6211848a7e6521e770868c39 (by decide +kernel)
private lemma c364 : SC 53753839 54046331 := ck 42 3592 0x9ef0316a6b0cb5b89dc6a2d6ab4e388746692a64f7a13563c87a730415dcf232ac0069babb921e6c2f19006f133b0dad1b934ebb02d8 (by decide +kernel)
private lemma c365 : SC 54046331 54339671 := ck 32 3622 0xf76d89c779be2f3ffaf2bd7bbcae75e82f3cfb9d95b9de71fa0ee33cef5995e79e2a76c6b9c7e8f2a6217b6298be2dab6d57 (by decide +kernel)
private lemma c366 : SC 54339671 54633791 := ck 44 3606 0x1a59d8e5d6df092b7507b9d55f11a21bf727101df66a90c1dd9b7f971d0d089860a839506d977b1d72b2cb04d9c84d4210f488059d40ad (by decide +kernel)
private lemma c367 : SC 54633791 54928483 := ck 59 3588 0x5f54ebeb864bf8ce0829da6244e5cc9e4fd955f3860a443730a6b2d4c9e2918d345f8d640a31dc4ef535ab39014ed8c4c8840d80dbf1baff9754c0 (by decide +kernel)
private lemma c368 : SC 54928483 55224067 := ck 45 3626 0x9b65c6081ae19b024947449be79a9d4cb007b8c7f0fe070393c09adc291bd823fa800e44b1ccdc95c9a736fbc70d6ef43630f078a35cac (by decide +kernel)
private lemma c369 : SC 55224067 55520539 := ck 36 3654 0x2d7816a3b964d654ec88f35ee302e8301cb3f3b71a5908d4342c5f02a2dd79649e70c1437e085af2946afb65cb3b5878d7345b23 (by decide +kernel)
private lemma c370 : SC 55520539 55817627 := ck 49 3638 0x206b44be7fc430caaff4497c7178e5b78ca03a63120b7ea41e2c42e27a1727d8a2e0b9c54da6d03aa4380f583af1ac211e949ff37e70b81e0 (by decide +kernel)
private lemma c371 : SC 55817627 56115617 := ck 45 3656 0x97588396a33f298eb3ecea2f2dd45729b8bd28f0525763346a21a58d0cf475979e3002fce266c0a2411f8cff0a498556177486e8b60c1f (by decide +kernel)
private lemma c372 : SC 56115617 56414329 := ck 44 3668 0x15fce05bbabf4008906e84ca7b89d6dfc1b6735a86acee27097f7b11fbe72b8c8f16ff6ce5ec7465f4fc1845686dd4c99911be3dae3d72 (by decide +kernel)
private lemma c373 : SC 56414329 56713903 := ck 35 3696 0x4ea2b0de0665bd60949638355b3b2984b1960da5c5c0ff9986fdedcb380e540a0fbf8e0dc7a123a048503ccd1e05c509b1e9e1f (by decide +kernel)
private lemma c374 : SC 56713903 57014291 := ck 55 3666 0x5b0faecd04850f66a908bcb86b0339cd56cddbeb9584d018055297cbfac498ee61bf58c8556934d5c92969e43ccf443c2c50be3a55ccdbc41886 (by decide +kernel)
private lemma c375 : SC 57014291 57315493 := ck 36 3714 0x1a6a7e2c52da618309878ed6fbdd4db631798cfb16f11d04fe6bff8d81e84cd35ae91d796130efdf67b8c3ae9bde1cc67c8f38c9 (by decide +kernel)
private lemma c376 : SC 57315493 57617503 := ck 41 3714 0x1252db70763269feb0422cf52f9c7e4e059e6719e8da79b22449570946f0457eae008af797e5626704bf95173d306b51babd844e6e2d (by decide +kernel)
private lemma c377 : SC 57617503 57919993 := ck 53 3696 0x4b093a9a20838faca71ec2689311379f88c1e003e1e68473e1d2465c936342c3f4fdee3dc259a34d8c9f26a905c036da2acd53d581c5ad80c21 (by decide +kernel)
private lemma c378 : SC 57919993 58223441 := ck 33 3750 0xb82677e24911d992a6296c75a6f30fad442b80a62e0b618482a76f3a1da73fa52644ecd15b6ffd855a4a49ab667f0652d10fc (by decide +kernel)
private lemma c379 : SC 58223441 58527739 := ck 42 3742 0x9a7aa4d2e1dbc969c68024f6de6d76a7e5f664761eaae0075ab9eb742b8cbac79c91e003a0b4bd993dd3670df8896ef22499f4c22ae6 (by decide +kernel)
private lemma c380 : SC 58527739 58832747 := ck 44 3746 0x14336da8cb5c6e3b51eb97fffec45587eb9659d97eae5404ce3f942fd3b22351c05fad00f2e8efa9efaa2a10fd556017094f3a32193fcc (by decide +kernel)
private lemma c381 : SC 58832747 59138701 := ck 31 3782 0x13721239d1e5c09f619d7c6c76b1e9e4eef7dd0db3ccb73050ef63d535a49506460fd69060abb9d7fccbe4a1c1bca6c19ac7 (by decide +kernel)
private lemma c382 : SC 59138701 59445193 := ck 44 3768 0xd1df4e148b7fb3deea63e72e5d962f2140682ae23bf73f43d5872647849ab916fcbb271fd750084ff02ee515f9c65e0f1d7566160d0d0 (by decide +kernel)
private lemma c383 : SC 59445193 59752411 := ck 45 3774 0x9ed27afa976af5c02e4db7bc97a2799239b9c4ac5a7ce88b880d709622a08ab013fb0f8d342e7546b0d57216bd1bc9e37848d339009261 (by decide +kernel)
private lemma c384 : SC 59752411 60060799 := ck 28 3820 0x7650c429155092d86cf14460758de329389a694a257b9ccb6559336525a624a5eeee46c903b41b04507288d2111cc56e (by decide +kernel)
private lemma c385 : SC 60060799 60369689 := ck 54 3776 0x12a6335beddd03d92f6dc77f3273667ba190811ea709ec0391e35fec6406d6006e607158bc4d4f087c8ee6a99a7ad6c9f431a022dcf665aac3e1 (by decide +kernel)
private lemma c386 : SC 60369689 60679739 := ck 35 3826 0x34e5ee0890d6203be44141a8b2d9fdc7d495e8993d57427c40fb056c47f3706b583be99f7dff986bd039d67600d6f53f6e6f3f1 (by decide +kernel)
private lemma c387 : SC 60679739 60990701 := ck 31 3844 0x12e15d7b973df728f8c95ed69b97dac4bd57f78e8b2cfd28839ccaad57773835cc2d7a99cf5cc109e2db9de6a1a583ef847b (by decide +kernel)
private lemma c388 : SC 60990701 61302139 := ck 46 3822 0x2533363d60aa5cb1b3031306a4c8d45947250931ed860bde155aa3860f5b667dee972538d462f57698815f2e826549dd0417f737d22cc7e (by decide +kernel)
private lemma c389 : SC 61302139 61614557 := ck 39 3848 0x663f39ea7b1e553dcaa4118d793b43d975b98d2c5d7c829be161819995bde85c70966c6139a1554d84b3bd22bf61376239bb10439b (by decide +kernel)
private lemma c390 : SC 61614557 61927577 := ck 43 3848 0x40e48229057fcd82a2a458a752a5ac05a89de5bc18771b92abb53d72777ef4707ebd1b1b3fc44015fcc46fe1570f72e3f002d1ecea570 (by decide +kernel)
private lemma c391 : SC 61927577 62241433 := ck 45 3854 0x90041a0b25263e2eca8a6af55a1e91f6f6323fce823b49b1ee47d0e3d2df947a8d282c3a339c11b346df4e3ab1da2373d44ca032e3359c (by decide +kernel)
private lemma c392 : SC 62241433 62556217 := ck 43 3870 0x4450b85e39d998d8a8c8ba86f73dd49fb42f037d05edf59a3403a623321dd6c1d2c08705f668b579bc285e5c7113bc67603f0c0c5cc82 (by decide +kernel)
private lemma c393 : SC 62556217 62871841 := ck 38 3888 0xadfbc0b52c0cca81d9062a56412bb89732fc833060e2a08e66c9c289cae1ba3932d6288ad2d816490431754fefa2905dcf4f6b8c3 (by decide +kernel)
private lemma c394 : SC 62871841 63188161 := ck 45 3884 0x9b9f8b5adcc84735869aeafe6564f39226d5afc3d1402182c3c354ff4d32a74fd14305d3b4d3b0c94fe1558d0b4faa25a1eb30adc21b84 (by decide +kernel)
private lemma c395 : SC 63188161 63505133 := ck 45 3894 0x8fee16bc75984c241042fb8856a5c9963db1f0f1c416e14cd095c00f43a0423d4011215e8fb0cabab27952a4830dd051a70a4eca9703aa (by decide +kernel)
private lemma c396 : SC 63505133 63823181 := ck 40 3912 0x282dacef2a1d27bc492ba1ece76637cfe26fc6bb256c59e9cbafc8fa8ade4651b794f17218598e0b02435d410ec6825d7193e814857 (by decide +kernel)
private lemma c397 : SC 63823181 64141859 := ck 34 3936 0x7ba5a3252b8a211cec16795c0904b482f996d437fcc7d4530cb1633a9851b550b0c001a97ee8b81868c9ba35b6ec93780d3e80 (by decide +kernel)
private lemma c398 : SC 64141859 64461503 := ck 27 3958 0xd2567bc7c3efbb948cb06a149f14e01fe7bd4f6bbfa09b6b24b12baf1ea2ac386f5c3cb4032018fca231d189cea0f52 (by decide +kernel)
private lemma c399 : SC 64461503 64781671 := ck 50 3924 0xb443bca1946af4f394dbda7f78d052980e83bc3a86f2abf702819d290b591d7ec1e5c7bd9910c8869a35821a5681a437268d8ce05538683e2 (by decide +kernel)
private lemma c400 : SC 64781671 65102831 := ck 48 3938 0x61401fe55ebf9d2eda3eafe347289e3678946e38d1ebe18e6fb29b6131d63858a83c8c085e77fced07bd0390fb0ef9c44228eca20b0baaff (by decide +kernel)
private lemma c401 : SC 65102831 65424589 := ck 41 3962 0x1241fdf973866d21d1479eba2e99e82aa54d3c0c961ea8f5186653892b9faf33d9a505f7b27a5cc4a82c285a6bc409bf8c54a5e40f6f (by decide +kernel)
private lemma c402 : SC 65424589 65747333 := ck 27 4000 0xb02dcd3efe7764ceec9ceaca70ad4f39a296923e2f88ba80886c789b7ad0fa08faed44b3ff858cc05e27dfaf7a4c9a (by decide +kernel)
private lemma c403 : SC 65747333 66070561 := ck 37 3990 0xfc58ec449b3b59ab624208b4e2934d26c2ca77e3f22d5ef1978fe1904a058c77b8066346b89a790c2521272d5177f16582f1367e (by decide +kernel)
private lemma c404 : SC 66070561 66394871 := ck 71 3932 0xf50451345b2afe5a2f8c9397c4c44dc8132af9b101230c2558742e44ec8f33cb253a9732c629547ff1d51c57a92149447ca42d7b8e113b8c4b2a9ec2c1f (by decide +kernel)
private lemma c405 : SC 66394871 66720089 := ck 40 4004 0x2f1738e7a9e4730b8dcd2b648ac1b850dbfc8db47a16135e71be60db88344bad21f55b7478b851e3470ac0e57d521ffb0157617c2d5 (by decide +kernel)
private lemma c406 : SC 66720089 67045877 := ck 42 4010 0x8eecacfde6f2dbb56f733c8a0076460ee72ccdadd86512424be743f7dcd145d58e4167801fe97096f895638c3368a0a21e9b5976cc4e (by decide +kernel)
private lemma c407 : SC 67045877 67372441 := ck 34 4034 0x70b13d30b991abbde7c47f9b4e84113b87f5ee244605a6e83221389943035b418d9b839e593d7a255bf555aeb6543efb2e1c48 (by decide +kernel)
private lemma c408 : SC 67372441 67699913 := ck 32 4050 0xdd717f5bddffbb5c3dfe02bd13df9ac5855c977b92b1dac3b2cd6b49ea5bcd3979eadbbd719be6929d378de27bbaab77aab4 (by decide +kernel)
private lemma c409 : SC 67699913 68028329 := ck 39 4046 0x60270be84b6d6042a2746e02c061a75867113c0556b01c9f89bf69a49b808e0e98bcf2142046dde4b1dc1063c956d71f1ac4eb17c6 (by decide +kernel)
private lemma c410 : SC 68028329 68357413 := ck 33 4068 0xa4db023f6daa0f0cba82e8e738a78f7e8add1ba6662f01e3384a33fd326668b4018d71c43070395e9a935f3a3b799c7d5c6de (by decide +kernel)
private lemma c411 : SC 68357413 68687173 := ck 35 4074 0x4e6cbf2967eddbff0b98f2968e9e70b0ea8057e26d6de8ce96fbec1a2e222ac99ad2bff44335a50716fb3e3fd7fa9622245586c (by decide +kernel)
private lemma c412 : SC 68687173 69018091 := ck 27 4100 0x136b3ba8251c55196a5157a857f840c11d2dd4f9762fac5189ec86f7e4c39385cccd9b66d2e15237986dbc03d396d6f5 (by decide +kernel)
private lemma c413 : SC 69018091 69349733 := ck 27 4110 0x311b22084d3bb00d8947acabe235fd15f5197eae6cca1effda290a0e9df1c3ff50c10889a8fcf3f5ff86cd0bdcdf4d (by decide +kernel)
private lemma c414 : SC 69349733 69681853 := ck 54 4066 0x14978f5de3e05c154bc198b5ae7abac8977280acb4b9a03897d27c645744c5f5720f2d684b0280736ff278b32dbdf5d999c085e81e595382e0a1 (by decide +kernel)
private lemma c415 : SC 69681853 70014779 := ck 33 4116 0x9f1fc1c50228fa510bc7c03a7e7c37fb397e448323ef6a08d9502619cda1a9b772c08a962cc0c21d485d6e527a68dbf613bdf (by decide +kernel)
private lemma c416 : SC 70014779 70348609 := ck 78 4038 0x65d2c3f9ddeb61f4e105b69201494c6251b510a40103a2d0fcffbb73f7f86f7f8a92731f3165833d6c6443388012c77c04443f1ee60989d96d04428a8e3eec (by decide +kernel)
private lemma c417 : SC 70348609 70683259 := ck 52 4098 0xe790f22991bdbcee269d0b8474a913bab651daeb8948fccf895dd9294d553f5ac27336f6720d8bc9cd83850a2820a16f4895a815fb84741f09 (by decide +kernel)
private lemma c418 : SC 70683259 71018681 := ck 39 4136 0x71ed09672d4865820f3f3a68dafbdc50f5cd0a8dfe7bf5eb20ffe8e0d7b12cbbb01f875eefb0d32821c74a9ff4dfb158e6bc7efccd (by decide +kernel)
private lemma c419 : SC 71018681 71354791 := ck 43 4136 0x3e1cc18b9689dc10f9f863e770693d6c5d4d6cfdf1c98c8935f60bdbb4fd37b5e1e58c14203784604b1bff49606d7bbd5272b8687f85f (by decide +kernel)
private lemma c420 : SC 71354791 71691679 := ck 57 4120 0x519bc85b89b0704a7298f6b294bde4d94eacfddda444a66c58a39e26c82aa0e09236cb45bba3a78de857e901de78fd56b3f0e2bc592b9b690b1bc (by decide +kernel)
private lemma c421 : SC 71691679 72029557 := ck 41 4162 0x1717175f08bc4d8c8eee27256e8c74da7f2923c13f2d4f31179a5193e946a58146123863ba823e6e4eb43cd614bfaf2157c497d57813 (by decide +kernel)
private lemma c422 : SC 72029557 72368129 := ck 42 4170 0x19def5883749e5ad1cb74269e56738a1da3ae8d9d0f62c6f729bf6be78eb94c37d9e7d2075a731262483b578c66307f3b4d5a4641cac (by decide +kernel)
private lemma c423 : SC 72368129 72707567 := ck 32 4200 0xf3b8f7efd7ffb4df4710d5af2daa9cdf60fa6ccac6f1ba6e0eadb7ba675bdf25bd62acb5f7bc834ddd0fa9e9f6c24529eb16 (by decide +kernel)
private lemma c424 : SC 72707567 73047593 := ck 47 4180 0x12aa33dd24a9b8e16103b308e49d282b8c3ba8087f8f7063ae0a2d425582a2afe7d1973188b838c536b09e09eb3159eec1e9f32f356598e9 (by decide +kernel)
private lemma c425 : SC 73047593 73388611 := ck 62 4158 0x14176c9ddd9286874af970e7877a8ad54dc05b612b0f0ad66dfc68cd755413c2d6e102bdb1ed3df2ff7508aebd3636bc07604522b840df1e6019f4e8 (by decide +kernel)
private lemma c426 : SC 73388611 73730453 := ck 38 4216 0x40237978c1dbb4b169c0c4ac8351b6e4da2fe17a94687413eaabaf9f44cbcc5f4447e6420bc72cb8e0fd904e2e0f0097815abd79e (by decide +kernel)
private lemma c427 : SC 73730453 74072923 := ck 42 4220 0x83e5511bf039c1b21074b56d8eb5886e77e05dd52805fcc51a5f0326cfc11664a0923a9f71ca1e30fb00b25873bab88216480113938d (by decide +kernel)
private lemma c428 : SC 74072923 74416373 := ck 45 4222 0x9460ab807292494781c96bd4277a285b48f646ba7c185c9fdef757c5228f6b51199e33509499d2546dd6f6dba8dfc20f3e2e8c5c6ac235 (by decide +kernel)
private lemma c429 : SC 74416373 74760533 := ck 41 4240 0x168a9f88d400174385ab4a3e6f556ef37e9a18d77033c371294ec54256a861decee4d563f7e227e3765cfad916a49ca591cf76d84118 (by decide +kernel)
private lemma c430 : SC 74760533 75105619 := ck 33 4268 0x9e9bb36b1c8e68ceeee3e24a7df66590195c28e0236f391f0cf2ce8e429f2dd6534391c8d35926fdff0ec8ad4639f3b65103f (by decide +kernel)
private lemma c431 : SC 75105619 75451319 := ck 42 4260 0xa5ddbf89e3abf8c60af2ccf5364eb0aadfcafc689483fd199a896b31c688bdaf9eb3829de0cde6e821bf4710e3da054d7bae050cd886 (by decide +kernel)
private lemma c432 : SC 75451319 75798161 := ck 44 4266 0xf3d3784aff4401238d2978f13a22997009a9f18adbf58d7d1ca68bb8597dd18bbbbb81c5096f68617b61befa94b129dc046a471edc388 (by decide +kernel)
private lemma c433 : SC 75798161 76145767 := ck 26 4312 0xb596d7f38b1124c5d0aeb81a2b745ebbed9d1e2ae78de438e80cf2cdae4ae6830325e059355f3741199ee951103446 (by decide +kernel)
private lemma c434 : SC 76145767 76493917 := ck 52 4270 0xfbbb440dc536b4b6f5ce4b4ad5b450f36879d74fa58366f1c6afe8f8fb9b8d1bf43aca10656742d208d925cebde6b7b924c231fbc05cb3441a (by decide +kernel)
private lemma c435 : SC 76493917 76842641 := ck 44 4294 0x1736fb626733eb662f37edb9f385af9e97484f4eb5e14bac5f66c383e90bbdf95a91778695942a57e0b433c1cf272b35a8c1f218e53ed7 (by decide +kernel)
private lemma c436 : SC 76842641 77192431 := ck 57 4280 0x5fa5fbbe91b7b4903d3a6656047ea9fbe5653c46c413f766835f65bd4d807b136a369515f20df43f4c7f996abfb478dd63f563e6726b061bcacc7 (by decide +kernel)
private lemma c437 : SC 77192431 77542963 := ck 48 4308 0x55a8c3a89fc40eabdde35fe10cc9bdc78e386ffcaf28a0a4ad1bd08796920d09cfc193adf754adb65beeded324063bc01dcb9c1870a62550 (by decide +kernel)
private lemma c438 : SC 77542963 77894359 := ck 37 4340 0x1598d4808cbd8593c1943f5f3cdb2b4d0b2e16f8c0d5aeefe88c6df36d7e61779784f5d029118ef0116838635691feb08aabf7be2 (by decide +kernel)
private lemma c439 : SC 77894359 78246457 := ck 42 4340 0x86c7bab2493be27f0d847cf7ea62d380527740515f615677a8859db83a3c6f5fefbce0b6976a0494ecdcde1224c32ae25ff54dcf4d96 (by decide +kernel)
private lemma c440 : SC 78246457 78599491 := ck 25 4380 0x73f41fa9465d192b2c259ca5ff30942c023d6c4e38382a6ebcfe02642a7c357f0ba3b40ff2652103edee35b01172d (by decide +kernel)
private lemma c441 : SC 78599491 78953377 := ck 40 4362 0x2b12e03a329e203150d660593742636dfac043664735279041b0f05f1a95d424fe940db3e72b862559881173e83526ddff27b4ed38b (by decide +kernel)
private lemma c442 : SC 78953377 79307897 := ck 36 4380 0x2cc1fb411f2f719ac95ed72e6d6f18ad9e51138962f6c2e71ffcf1521f30e9417b6b863dc230c7cdd16291f23b83209e4100c5cd (by decide +kernel)
private lemma c443 : SC 79307897 79663193 := ck 29 4406 0x189403469601f50b9a07a96d5dabe2e95566d45a1ca0d40f6b28b8ee80fecd2fb0e08d9047f4f8b026c58095ce5cd33b24 (by decide +kernel)
private lemma c444 : SC 79663193 80019143 := ck 39 4394 0x308852ab1174f03ed980c0c4391c7d84d7765c235f6591a8850d4ab4de701d045069bdd3c8868a09276d981c7e421ff6b50c7568d9 (by decide +kernel)
private lemma c445 : SC 80019143 80375929 := ck 52 4378 0x59a10068842e482cf7d63fd3611f56f4a75de1f65adfc25b7947f65229bede40bc3ec73cb1221de40a57adb4da64a0278c5ea4acbf170a4323 (by decide +kernel)
private lemma c446 : SC 80375929 80733739 := ck 48 4398 0x494f67a5a8e50148ed03f0a8b408cf4f86976bbc2e009fe6cd9ffe929ff66677e407c5289b33f8e1470ef7d7558b28308b28549740103e0a (by decide +kernel)
private lemma c447 : SC 80733739 81092357 := ck 38 4428 0xd82de34d00632439f30ac9a9e817070bee482a94d582802871795184c69f680a6508258a3c2ea40c0bcb83d85e0720de69c0cc0d8 (by decide +kernel)
private lemma c448 : SC 81092357 81451793 := ck 40 4434 0x294a3d033fd25d15a94a9cc48168dc5651dca63ab925eb378e7161757f9dd678c55d0c820287bb1eae9de1911152b97b0e5810dfa60 (by decide +kernel)
private lemma c449 : SC 81451793 81811831 := ck 28 4464 0x158fa22fe9eef31355e62ecf6d2e35c9b84094aa44f3aeac0f0c56013904fc57983b300f9377f23b3ef6f61ebc2942d1c (by decide +kernel)
private lemma c450 : SC 81811831 82172911 := ck 31 4470 0x10489ae11f4d2a290a03a485aa309d1927755cd34ec59f1d1a790fce6c58868b584fb9be84b4f89a8715899ea57f9ee30afe (by decide +kernel)
private lemma c451 : SC 82172911 82534693 := ck 33 4476 0xaf0293b7cc4d5ee74fa6638456cd84bd5a5c5f9e5eeb945b6938c0d5d730bccca382d710b9e2c2c61ed1e6ea6e9a91fb0179b (by decide +kernel)
private lemma c452 : SC 82534693 82897147 := ck 41 4470 0x17b97823e33039e718c442f88b4e3d1344783d1d23b9ac578babcc5669f547c3db6bc2533ca738f2762efe7ff852d64bc740b8736db3 (by decide +kernel)
private lemma c453 : SC 82897147 83260459 := ck 47 4468 0x14945dd68777fe96961b35b661c4ea51d184362d34700cd8181906fc3aeb96d565d4d8547c6258ebcef14fe0f6f72b26f4b97ccdc0ae7312 (by decide +kernel)
private lemma c454 : SC 83260459 83624533 := ck 42 4488 0x5b45cd9a115ecac0eeb891b6bc4ecba4c24137339cc73814ebab99bd488d8cda40b4405fe07d2dd967eaddbd12077f068fc7a41585c7 (by decide +kernel)
private lemma c455 : SC 83624533 83989117 := ck 40 4502 0x2871e6f3dc8f188564feb433d8a20a234f2963155e22b698d743c687ac2d30eb841f3340accac5bdb697fd6a29c567a6372f0b5046d (by decide +kernel)
private lemma c456 : SC 83989117 84354481 := ck 47 4498 0xb3e9e6d891b1ad5f2561f915e8764d18e3f68b45e3dfa2181e08937715420d5447565da4354c3f8afd4f0b54a7ba5b8b87f2e7867bd138c (by decide +kernel)
private lemma c457 : SC 84354481 84720971 := ck 36 4532 0x30407b6c8bd76e1c0a6293bd97eae92a1645b4c0e39a1ce4c0f4eec2aa9e650d781eef5a445e7d7dafcec5bea7e07857acd712d1 (by decide +kernel)
private lemma c458 : SC 84720971 85088261 := ck 46 4520 0x2e371394b4df22eb721157cb5364bd882d12a6492eced6a45946fde7ff6c884df345d78143a0411353ea1818af438014be6493192a23617 (by decide +kernel)
private lemma c459 : SC 85088261 85456561 := ck 29 4566 0x189464d7ec7b2a1a1089c6665c3a682ddcab1ba5b39a21ded73cca48500df13548ee31fdfcb7f12be51ae7f7522a3d0ad6 (by decide +kernel)
private lemma c460 : SC 85456561 85825477 := ck 46 4540 0x34a4aea33140a99fb79f8105a4cbdcd0cbef99fda6667ee9be1d6e9e6fddd47185ba2c5bd503082157c83258e0bf92456f2da3ab6549ce3 (by decide +kernel)
private lemma c461 : SC 85825477 86195171 := ck 27 4588 0xec32ef9663adec2fd527e93668c6c0df58e15695256daceabc10d35f21e521ca4ef8b9ebe796feee6cb1da85abf3fbb (by decide +kernel)
private lemma c462 : SC 86195171 86565623 := ck 29 4594 0x182a778e188ff2c130087045134ec190711a9448ac76091a7e04aa117bd8f7e03cf13b209561c0df388bd32c5b5909d172 (by decide +kernel)
private lemma c463 : SC 86565623 86936753 := ck 39 4584 0x68a07833f9890cd181e27fc0d91945b0e96904afeaa5b006f52485f7da7eebd355d78b47277283df4dc0a303d20a44a691f3a8b557 (by decide +kernel)
private lemma c464 : SC 86936753 87308783 := ck 43 4586 0x3e111394d823734cf6a4b9c566683faa1122f4231060a483c6d822f24c2143d748e967b0313aaad636c3b80b674a1664c4afb94974f25 (by decide +kernel)
private lemma c465 : SC 87308783 87681917 := ck 34 4614 0x4ee12030b14426e7bb27350851c0df90f9e08ce48e25de01c11c7b4ff96e9ea62747b4d2b2043d15ab43a0e778c013df3c7a70 (by decide +kernel)
private lemma c466 : SC 87681917 88055503 := ck 46 4600 0x30c24cc7152ee645ed27df744f471c68fadc57daa2425297d6ff406bbbc3d00bdb51c46dbd3832d1773260bb4994846ee9ab093702d3a7e (by decide +kernel)
private lemma c467 : SC 88055503 88429927 := ck 49 4604 0x698d5ee29baa51c2c4c78f3b034f47326c091f9e6871c75c7226d945aeb62c115be47eadc983bf862351f7a5bd9ba0bb8aa4aa77a391f6bc (by decide +kernel)
private lemma c468 : SC 88429927 88805177 := ck 49 4614 0x1fb908b84969aef516312cb12a28dd68ff7be3dbb6ba9f8c04bfe69672e8be31a832d7c7b0e05c3f46f04de17730f4f7f61b3ee7f2588d3d9 (by decide +kernel)
private lemma c469 : SC 88805177 89181317 := ck 44 4634 0x1ae4a4f65b7fa946ec3a5e11e277201bf9a359e9a65fc3e2a86ae1336e752e08cda8b5dbc59f1904589372c0f13262b4f338ae2667acd4 (by decide +kernel)
private lemma c470 : SC 89181317 89558111 := ck 44 4644 0x15ca04c00dce63266b0302d829b3d90b7c448bb7817e0faa4ef047a141bdfafaa49e6c063b95a316752dde347bf80bc07c836f95094b84 (by decide +kernel)
private lemma c471 : SC 89558111 89936023 := ck 34 4674 0x50efe29a66bfee00a4b8a329424a1c2c5d55c6ec27d5e80e4209467a584580ea9b88f06d57a9a8750d679bbf0862f4a480e400 (by decide +kernel)
private lemma c472 : SC 89936023 90314363 := ck 54 4644 0x1179631a3bd4a29df9ef1e767d6412ebc7424701d53fbc5be6e7292824cc852cfc9e1fffb88181294b58caa985b89b7fde45451d650f84e3e52d (by decide +kernel)
private lemma c473 : SC 90314363 90693737 := ck 43 4676 0x42ffe0d1f1e0627744bf13398dcfb1cf49936a87c32e58d266ec28c43427fd89784176412be8b129f6f7c7844a793b60a3b81425a9923 (by decide +kernel)
private lemma c474 : SC 90693737 91073797 := ck 40 4692 0x331e2b97e694b59e286275e9d4f92ef0fcfc79a5727c2c73091f2e42b5aefc19955def6afda129ef7a6c4a6893eee841c37f6c02f62 (by decide +kernel)
private lemma c475 : SC 91073797 91454599 := ck 44 4694 0x1a40c8b38ff6319d90885229204859bced7d8afbeb4552bed2924b43505936e4d9aaf7ab71ac1795a7e58088928cb40c96a7db967dd419 (by decide +kernel)
private lemma c476 : SC 91454599 91836383 := ck 35 4722 0x3e56f971621672d9cbb63ffe3802242250403a6e9dd0f67fa5f3472da5026d9eb9405e9230a79cf5f392f80b45d19fd80915ac4 (by decide +kernel)
private lemma c477 : SC 91836383 92218853 := ck 35 4732 0x50ed85f0d4971eb1675e86d82123f9afac436b135b705cb5079af652fd23b89534bbbc0cdc811d1c63c11ebff77e1d6a87f4daf (by decide +kernel)
private lemma c478 : SC 92218853 92602039 := ck 45 4722 0x9b38f70b4b49c27757e2411e2b2acc592dd7c1c0eb87b0a2227c516cfa8469399a88a7b3661aaf0bc21d1b54641523bf962d4bcdf40459 (by decide +kernel)
private lemma c479 : SC 92602039 92986067 := ck 41 4740 0x155732a99003774fab9afa932f1c50db10dae6b0ff5f5d74436067e8c43f5b2615a6b330a71fc93ad39c7d010c94b13d55b906e22136 (by decide +kernel)
private lemma c480 : SC 92986067 93370903 := ck 26 4780 0x3adcd7f9c77302fb507c4e5ac2bfde9358c2c281a6ac29a86efb203a4402f93bd16aea0499083e3025929fb4a16fbd (by decide +kernel)
private lemma c481 : SC 93370903 93756541 := ck 29 4784 0x114bb0bd945d6066621674057e3d1d04a93f095703528e339d78de556989738bb57c716e9fa70463ab28c5b4f5e554a393 (by decide +kernel)
private lemma c482 : SC 93756541 94142963 := ck 32 4788 0xed5fedb3fddd93edfb5bb75b8ee3dced76fc48e51d6b3aef59d1f59d734a06eef862585f359d99989637aceac936293d31ae (by decide +kernel)
private lemma c483 : SC 94142963 94529957 := ck 58 4746 0x185fadcdf6c30cf3bb9802c8d22dcd63b0ad7d4c5767b59447c5e1829bf23c36e55fb07b0b0a614282964073b65f979224ad9fb8da9e5bb9ed2d92 (by decide +kernel)
private lemma c484 : SC 94529957 94917967 := ck 38 4796 0xd4074fa304c2e3661e058b7285ffccdea0dce0cca81c246be6465cd05f3e0360b27baf5683e6eec8d7dc5129b741eb99662819984 (by decide +kernel)
private lemma c485 : SC 94917967 95306833 := ck 44 4792 0x191509e81ba4ba03d352af1cc0b0b80ce57642b23d2d9c87d4f0801bd37da321c47fed75833875483e57f30a1b404432940c673f8e8ada (by decide +kernel)
private lemma c486 : SC 95306833 95696291 := ck 61 4770 0x56576905fb04c9d22f07f4cf1988edffc71a2bdb23d9e9334e92f04e6d532a1e5dd63006b334c14611a592dec65206033951c7d2a8dca7c23a065f9 (by decide +kernel)
private lemma c487 : SC 95696291 96086503 := ck 65 4770 0x315627b22ff7901e0523acd0b3cf3b6cc305784fb809cbd1977b20c7271d548e52fd7ebf2e78460ba9d9ec454f98ea6f458dee52436f2e00485a2a492 (by decide +kernel)
private lemma c488 : SC 96086503 96477889 := ck 40 4830 0x2f175829d41afe861137e8f54729e3b97847dce3327a8d9599a8583ae7e28b329444368a1146111cf3dbb403f752c5df0c1c6a855d3 (by decide +kernel)
private lemma c489 : SC 96477889 96869987 := ck 37 4848 0x15835fdff664d1f7c8740a0cb26b22c405c4913a5c17fb0e26279e718b8619c59fd3497788964dc76a2cbe4401bcac05074e6cf8d (by decide +kernel)
private lemma c490 : SC 96869987 97262611 := ck 49 4834 0x20442eca34b81b4da79800f16a39ce8510374ada3df4825d39e27e531ac136a917ba2aef03cc7d60916c1bade1598704ed729c869ea867248 (by decide +kernel)
private lemma c491 : SC 97262611 97656179 := ck 32 4876 0x57a9bbf319d7e5fd65ffe36fffdb9fdb99db4f33af6769e555d4f1d05f1de563cadb3db6e3be4c919aad2d3d6cbd611abab6 (by decide +kernel)
private lemma c492 : SC 97656179 98050417 := ck 55 4842 0x34c54169058d0265233fd597e5d845d7c97a5adf56704e03a38fbfe2c57ec5bce580462f98fbba96a1213b478deac3b6966bfdf0aec8e1f8bb8d (by decide +kernel)
private lemma c493 : SC 98050417 98445449 := ck 41 4878 0x8e07edc6143a62d86ad0cc3e510c1ed47b630b43125e4e290756343a77b11434c125619520f7b02732d2d5ea2b55f3e206d05b74d8c (by decide +kernel)
private lemma c494 : SC 98445449 98841397 := ck 60 4850 0x169db32def0ebde367e633eba975f3de90b69c7ee5ee6ebfa137deb55a548032649232a088e45b153d44cf6983ddf0fadb8021f1dee228436fdd46f (by decide +kernel)
private lemma c495 : SC 98841397 99238079 := ck 53 4876 0xf6e308598bae00982fdbc2b5aec09299f29c6fe2a90a30ac11ab31369141c1aa09b5e9a7d03702460aaf6886bac6ca658c25a9f62494fe899 (by decide +kernel)
private lemma c496 : SC 99238079 99635663 := ck 39 4914 0x716b208f313e19653189cde00cb6b3034618863d5da4237d44507c88652e0627efe00f6d0fddabfbf0abc9dcae120605b56167694a (by decide +kernel)
private lemma c497 : SC 99635663 100034281 := ck 44 4914 0x18f80575b713a1a49976cdd5e194f43bc37eec4fbdf106d0e3d30f8ab9caeec13314c713d0396a7db45f0ebec488156bc8ae59bbe496cc (by decide +kernel)
private lemma c498 : SC 100034281 100433401 := ck 43 4926 0x370dcc0235786239cbd0f73cd4a5c53bc9897b3f56934e7820398e4130ebd7a5db654730345e5639bf06c2c75b9112b08942738d69046 (by decide +kernel)
private lemma c499 : SC 100433401 100833413 := ck 56 4908 0xfe1056f7fb48318b7895f482ad709be527147f82a47978270d2239b36ffdcc26c06dd8ca3ab0be469d93adca88642f96f502f7e5baaf65bcfb84 (by decide +kernel)
private lemma c500 : SC 100833413 101233907 := ck 75 4882 0x437c670b09df7ae57f7127bdd9eb29b8a38e45548e86fdb71b5bfd3363721862a4b17783fe0c0b7c428b7b88881bf30bdb1f980893959a5459e31d36ad815 (by decide +kernel)
private lemma c501 : SC 101233907 101635511 := ck 50 4942 0x9f825b0db9a12a71e5bd906be7159bb8bb920e4bb614e48f122ea5386fa85f08811c53217bc566c19570dac6d42b779ac223ff6d43bb5abd1 (by decide +kernel)
private lemma c502 : SC 101635511 102037997 := ck 36 4980 0x2d9b4b83fc033c1bcd00429591ff09e9de1d51f9f6ab0b2fc2d512ec339fa0c23263e895610bb36b623333d59240ed60d4ff73b9 (by decide +kernel)
private lemma c503 : SC 102037997 102441041 := ck 37 4986 0x1461a89e58a742ccd2d2de8a64a88b6ac796e91f07ebfedbaa735a4288112aee1c9d5e5ebabb7f29e6ce1da4ae4ae118ff62b7542 (by decide +kernel)
private lemma c504 : SC 102441041 102845077 := ck 37 4998 0x166cae800c04f552fa05348b267183d820d912190a7590d2e79760c5aa21301269718ff2942dc3ba94181e4412ab9c6b72c1d7bfa (by decide +kernel)
private lemma c505 : SC 102845077 103249843 := ck 34 5010 0x743d87ff54429775a4f33c3ba05097622759016564d471ea486e675cbc108914d378f2aa589c6250a063fcb78f9636061eb6f9 (by decide +kernel)
private lemma c506 : SC 103249843 103655701 := ck 26 5038 0x875617ac9b2b5a84c463231b7875979a84a93a11ec55483c681c86990e042ed5eb545dc7f3e19048dd60847d009f15 (by decide +kernel)
private lemma c507 : SC 103655701 104061869 := ck 47 5004 0x1245c41e60912baefd6f7a1fc8ab4878b28a21e176badc10ec7860b13f29e8e65747359b9020f3f499e21e19afdc3fbb332832842031a1b8 (by decide +kernel)
private lemma c508 : SC 104061869 104469221 := ck 34 5040 0x6e29ea0d22da3794da89bcc1a3fec85a9a1ba7fc7a6c9050cb92737139fbd5f5d4f1ff70129edc328bbdb576709be609af165e (by decide +kernel)
private lemma c509 : SC 104469221 104877229 := ck 37 5048 0x1af21e968e994ba974bf208ac4f26e280313537ba7324c204213f93647fabba549fe8f521c0f63cc392c32ab7e4b1ff7fcde57bd4 (by decide +kernel)
private lemma c510 : SC 104877229 105285937 := ck 30 5072 0x1721540fefacf83746cc2a5f9923cb5d145eea77ffb0922192f40cacf8026f4f4afb30165840fe14c4a050f3a0f03ffa426 (by decide +kernel)
private lemma c511 : SC 105285937 105695549 := ck 49 5040 0x211512ff4786c78259dea55cb609847db4b88e3df0b3ce75bbecd590b8490822d74c51fd50fa05ba0d98783e5bc3eafe82dfb48472eb32146 (by decide +kernel)
private lemma c512 : SC 105695549 106105933 := ck 37 5078 0x1ab08c2e4c9a3c66a6166252ce0dfb4f48c17f5a9d5552135e47d620aee85225343ee54ff797ed8ece7f9fdc3644271256ca2d100 (by decide +kernel)
private lemma c513 : SC 106105933 106517219 := ck 28 5102 0xebc35cd4572a118dd9a050ce14541f7dde1f54426cadd7b1761f8faffe395fdfb78bd779e4b7e75bdcb299663f66cc17 (by decide +kernel)
private lemma c514 : SC 106517219 106929311 := ck 32 5106 0xbe7bfd633df7b738fabe97dfaddbd8f4738df77994a21af7898f34ce6b7bcc5f6ae23cdeadadee6c00b6d467788db18dd2d8 (by decide +kernel)
private lemma c515 : SC 106929311 107342113 := ck 29 5122 0x17194495dd3b85dd2c6bac6f38ab96ab7889c688e26b869635c252c85a8f7bb382b7b6edb0713b2dc79010322e0f708041 (by decide +kernel)
private lemma c516 : SC 107342113 107755693 := ck 41 5108 0x1711d9fe8eeb070d802282b6279fb9df72e75076a8a73dcdfe0580ddf2b1d1f68e4c3b17d4e7eeebf2610d1d195bd17315e61cb220e6 (by decide +kernel)
private lemma c517 : SC 107755693 108169969 := ck 28 5142 0x10f7f0cfd19add15e71196f8802e6bef425124b897eed007d26128e09c888511d97c534dffea2ad6f8985a9d8b09b9a40 (by decide +kernel)
private lemma c518 : SC 108169969 108585049 := ck 40 5130 0x3592313caf5d45a620c6d12597fda49335929754f45bab39f7f4ba25dc4fbf4880763c30edeaa1eca5468017edfe8eeacc65c740680 (by decide +kernel)
private lemma c519 : SC 108585049 109000901 := ck 45 5132 0xa221a888ac3ff024e825157e303f78de27ab7f3b78a2e9290788533ac184780d6e4d004f80e9ff5a77f7ff26d4a3ad7d034b8a5879805a (by decide +kernel)
private lemma c520 : SC 109000901 109417753 := ck 30 5170 0xaf012dbc9e3c17813b8063f2e29413a2802f96c497d4e612feeb4515eeaadb479abb86d21f6131c24f7c9912324bf7f7f0 (by decide +kernel)
private lemma c521 : SC 109417753 109835207 := ck 52 5136 0xe0f531e7b0a8e22e4c45b8d740d0b18c99c007960ba3a3675ea7c3c372646e5a04899cb46cae13e6c0430e00bf5431104258c4bcbafdf1c6e9 (by decide +kernel)
private lemma c522 : SC 109835207 110253457 := ck 29 5190 0x18e054389871781f816fade3ba78fc31e5b5e90395da8251e559ff0e42b4f7a24379606d1e7b6af2494d2510cff8b112ed (by decide +kernel)
private lemma c523 : SC 110253457 110672609 := ck 48 5164 0x6c174042c85dd7c61c3f1980cac5025be25091253e853d7d667104b17d142704a1b81212611e03137939a34ddbe5f4580e4792121294be37 (by decide +kernel)
private lemma c524 : SC 110672609 111092453 := ck 36 5198 0x26e8dadbdb1c4f78942f120c15a14958b9f89945079cfd0b0be2c1a8bdbd294ba8dce801149cc55ee82094ea245e0521bce6a192 (by decide +kernel)
private lemma c525 : SC 111092453 111513179 := ck 29 5220 0x1515a1c4115b4d77cd15da57d102857bd53f934e3b07adcae90d551cf8520dd69841946e548fd88c3e935cdf3fdb8034cf (by decide +kernel)
private lemma c526 : SC 111513179 111934819 := ck 43 5204 0x42edeb14e89dedc5802595d81dbd8e06b804782a3692ea9f910a0afc09b188a0422c9c226c4baf2eaec57238cef82386793cc0a7ec7f6 (by decide +kernel)
private lemma c527 : SC 111934819 112357081 := ck 36 5228 0x2378acf7609fb202e39bf67dca94b111adaff452251effb7446982eca4bddd77a3f34295594655fc9c67fb0fb1b1f55ef95a8ff7 (by decide +kernel)
private lemma c528 : SC 112357081 112780223 := ck 37 5236 0x19682efb9ca39d42d36c8bb954b70c3eb7c427f0791de69176200adef5715155b42960930dd93f2d46ca2ac9f6328d2ea813ee3ef (by decide +kernel)
private lemma c529 : SC 112780223 113204041 := ck 49 5222 0x1a59096d14954344a6ad06365d00aa8c484b245bbc60557479334e806ad25d57ce0a5ae9e1367f7f7c897d28fcc8ee914c7af18c36064ddb5 (by decide +kernel)
private lemma c530 : SC 113204041 113628811 := ck 43 5244 0x443b83c69f59bd1c29fc70eda9ad0dac24894bd9d8ac65233f1b7deca4ad7028570eb8ab2965f04371258bc8ab6a45d7f4559cae40053 (by decide +kernel)
private lemma c531 : SC 113628811 114054341 := ck 38 5264 0x5919921bbcf233bfe4194a2da5aa5372fcdcc9f1cad35a28ac6c51dc22422754041ffeaf9d8aa21ada1e80eef98758953ee8f660f (by decide +kernel)
private lemma c532 : SC 114054341 114480563 := ck 52 5244 0xd3493e7878f0d8bccb8b771d113d51ec42c3454dcf26b7eb711c77e06a11553bb71c75fcba8e35deb39326e473b81f17ae72cc86aeda9cd882 (by decide +kernel)
private lemma c533 : SC 114480563 114907651 := ck 39 5282 0x6c027d1a7213d1d1d1777ef315b097d5ffe4449e68ecbefe36423071dcd0391cafa7645324ff5d801435e422e165f081edc737ebec (by decide +kernel)
private lemma c534 : SC 114907651 115335527 := ck 48 5274 0x54fc1be255d3e238e459b5df92d4f24aa722e08da58d04407dd8d707f3bff6a258e8b01f8765d677a0190c79794833432dd9a585f1acb8a0 (by decide +kernel)
private lemma c535 : SC 115335527 115764247 := ck 33 5314 0xb564be48894c9b87e2ade9b44c9ea5fe63eeecb78c1ca983520b37acc937590b6940ccf3746fb13216103ee434b541d275528 (by decide +kernel)
private lemma c536 : SC 115764247 116193787 := ck 49 5292 0x203124abe990dc79ec3f2937d80a634054819f88d415b74c6c679c531960b072f11d2f03147f0205e16ba188356a61592c8fcc7a558bbb3e2 (by decide +kernel)
private lemma c537 : SC 116193787 116624129 := ck 41 5318 0x167be56fda22a3e86cb3d36d32e8d9d86f858816a3081d1e5e01345bb914ab281dc232a9d120138f4b95adfc718f30ba5333a54bf8eb (by decide +kernel)
private lemma c538 : SC 116624129 117055093 := ck 52 5306 0xd8ca1a96eb7b38722946fca533bf78a75443fb514e0112ebbd6cb61b9b2cd12fbb752bed9016984cd97b787e5747f5a8cba43ac84be41d0146 (by decide +kernel)
private lemma c539 : SC 117055093 117487049 := ck 33 5354 0x71560d6ed48ddd216cdeca90146aaed89d193eb3c499bc44febebbd8e1cd9ccb73884b069897eb8a1ffffd5a1195572f724da (by decide +kernel)
private lemma c540 : SC 117487049 117919517 := ck 45 5340 0xa15421749de9128b7bae20a56b3943d376ff5625bcf59640131c486273e9116c88367644f87c80323b7ce1c1efb24cb32bdb1fa99f0286 (by decide +kernel)
private lemma c541 : SC 117919517 118353043 := ck 44 5352 0x187477f1d0f85d115983f738bd466731ae0db4d9ff12de5d8d0d6703cc96fc03480f694914bbe99e64f2df3269626dcdd41cd43c0d055e (by decide +kernel)
private lemma c542 : SC 118353043 118787117 := ck 51 5348 0x36347f432b22fb2a28186e07918f207f70322358348b8803c24d6ee20016e4e7401d543b2ffcac58fb0fb6e2a3d2fa4010d4917d7a7dc1a9cb (by decide +kernel)
private lemma c543 : SC 118787117 119222143 := ck 42 5376 0x9f2003af44fa1b57842bc7fd23f6fd02ed7489968601012bcfb51524fc3f8b0d7441428c4d9cc96c42755bc0f3f50116efd66dff5531 (by decide +kernel)
private lemma c544 : SC 119222143 119658101 := ck 39 5392 0x402c08a165da2ae1da9a397f138c9caf4551f4a813ea002b5d4af9e094cedfcdb8dfddc6d5f8270ece7c8732d0d97f8d8fc50b3277 (by decide +kernel)
private lemma c545 : SC 119658101 120094903 := ck 40 5398 0x2c766d44ea922ca565b6d296ea09343558e7639ba69924bdbffb49bc822d8557ea9ccfdbad2e1b73ca4c435336a5c02f87e943375ca (by decide +kernel)
private lemma c546 : SC 120094903 120532609 := ck 36 5418 0x2ed7b0196589bac178b8c66ebfc0089739e0483c3e8914ab3580e3db353165ada49c16e30938867218ddb36d95a58a095e2b0ea7 (by decide +kernel)
private lemma c547 : SC 120532609 120970699 := ck 34 5430 0x27dd2f7d8ec55e2be9e84a4b5246d1f7abf1057d3530639f576cd6485d2bd129faffacdf2f4afc611795f0a697ceb4594acbc7 (by decide +kernel)
private lemma c548 : SC 120970699 121409579 := ck 47 5416 0x1334c4a3d9ded8ebb26cd8954fe81fd6932ab2189e6af261a477b385ee6807f0e4a38df351ee7350407e9c600dafea2ac1b92f17224ed82a (by decide +kernel)
private lemma c549 : SC 121409579 121849477 := ck 51 5418 0x366571cb9655047d92e22a639d0bc96e6737230c701fcda82d65b0de09853610db0842734466af40007932c873b98ae7184bd5814997f59595 (by decide +kernel)
private lemma c550 : SC 121849477 122290037 := ck 32 5464 0xb721c07777ffa14ffb9afffcdbfb3ae62fe0df3e55f966fad0eb2985651cdd245ac7739a37a4ce7a9db87e3ef8b726b7e8f5 (by decide +kernel)
private lemma c551 : SC 122290037 122731351 := ck 33 5472 0xaf87ee3874b2a87b7273ae5a7fbb058076f00d48789e1d47a8de14a2d012cf8c593647d0a893f835e75ac24d7f1121f5fd1d1 (by decide +kernel)
private lemma c552 : SC 122731351 123173647 := ck 39 5472 0x3766bd18314d2c6b630af467da34ecaebc56e52631ee452dd61c725d36a2b302647bb13c29087ca672c70d4b8d7a8fe55618da1052 (by decide +kernel)
private lemma c553 : SC 123173647 123616579 := ck 40 5478 0x21a6e98fc35dcbba9deb545e51527ad8b9e1bce47ea3b1bbde5d60fc3823e5013876e52e1fa8692a0e580795333127781ca506d6bd8 (by decide +kernel)
private lemma c554 : SC 123616579 124060259 := ck 45 5478 0x8fd8a6bbf67307c124b6b89d3dc4209fab1f5c35d78dc1ab7171184c2cf8332a671b5430f026dceb12251c6f1ed0b704a5b4f48d537ddc (by decide +kernel)
private lemma c555 : SC 124060259 124505011 := ck 44 5490 0xfd6b2148e4ae50815680a7ecb4da647853982e8819b189e96df8ab8b737473c8466d2c632b61f7b700184340bf0e7e7cee999cf20faa2 (by decide +kernel)
private lemma c556 : SC 124505011 124950457 := ck 48 5494 0x57f89bb9eb49b0cc7a139a286c6d3dabd723e3479c2dc0b9a1bfcf84241bb5e5de745d3ffcfc5406e1c62f2390aad88a92dda005802dec17 (by decide +kernel)
private lemma c557 : SC 124950457 125396837 := ck 29 5542 0x1577058150cd812eba4481c6aee56a6df59f0f3df3117e948e93e564111636fb85fff5a7b212963cda720284798f0b025a (by decide +kernel)
private lemma c558 : SC 125396837 125843617 := ck 45 5518 0x8ca711bf36323cbe6c47f47e175cdca56dde8f55e7acb80e8f633bd112d1e3bba1830a9fab2365ae713d8e58137aa6f8f047b5e2b9ebea (by decide +kernel)
private lemma c559 : SC 125843617 126291593 := ck 37 5544 0x1af7754760f5832c9611ff465a6892e1078dd2f53c11e411156ebea69eff1f4234b464c56dec205b208d0165e59d4b8c782adac54 (by decide +kernel)
private lemma c560 : SC 126291593 126740171 := ck 46 5538 0x115dbdc7671c2900468107186bcc8781e2aa1f5058ee85f6475dc81b48529e078ac2cbb6f9fe90951d4a1c6798acb4f948ff8d68b1634a (by decide +kernel)
private lemma c561 : SC 126740171 127189519 := ck 72 5496 0x2ade57ea38ae090b0b1bdf873e4717e02734387c64b808dea7c8bcd8848194c06748f7337ee06c67fe92647f329afda85b596ed86f33552ccb0b155e8642 (by decide +kernel)
private lemma c562 : SC 127189519 127639769 := ck 43 5564 0x37ba62406ba19f3706c265c67b16bcc4357f471b26eaeade60d4031064a1540a8a372184b777075d00c4fa8cdf75b5ccbc3db36178595 (by decide +kernel)
private lemma c563 : SC 127639769 128090591 := ck 39 5580 0x226d69931a720f75302fb89de2992ffe3832363ec0854c0e3f7d0a8ad1c614803347a88ed24c6e63530e7fe747e4786d84708579f3 (by decide +kernel)
private lemma c564 : SC 128090591 128542199 := ck 47 5574 0xffbca18814da82419a43fb8f64ec98a21518dd14e9f7f4d5c61f4c32dc7487357c5fe7240493fa995ab83685f06dc37696b13893a26c1fe (by decide +kernel)
private lemma c565 : SC 128542199 128995051 := ck 35 5610 0x5113c6e9463000640cdcfc3ab0586dadd8612212897b2c3ad9415e395c2b220248f50d84e618c2c6897a43640cc1bc75b06b612 (by decide +kernel)
private lemma c566 : SC 128995051 129448679 := ck 25 5638 0x7bc28dc56e996028e145397f349c17980181cfd9cafed562cd72e93a65f778d871d2df18b73546e65c07e04b0cbee (by decide +kernel)
private lemma c567 : SC 129448679 129902779 := ck 46 5606 0x3af385c23d02b8b8b4634a2b51c0802fb0681f3608f830c548dc4508509a868536127debbcc4b899ebaeed29e593a3f1cb77f63e77468ef (by decide +kernel)
private lemma c568 : SC 129902779 130357807 := ck 33 5644 0x92b73cd19d8d8201d5551c35ef80d790c1ecae01f2d3897b1943077763c4e7f7aeaab9d3698bce0ba7f08af6662d739bc713a (by decide +kernel)
private lemma c569 : SC 130357807 130813607 := ck 35 5646 0x4529bc200e0469633ce866618daac5f70a7cd11b012f83884e3fe46716b1a7d4b639b99846be1995f52b225764ac65e26c3a228 (by decide +kernel)
private lemma c570 : SC 130813607 131270291 := ck 38 5652 0xd69c6e136480e7819575be004364790782e659ad57b3d98681fc1f1a83f73048be17fd997990150041d3e0dd9f04df0a6ece32cfa (by decide +kernel)
private lemma c571 : SC 131270291 131727613 := ck 34 5672 0xb4468d8f3df2bec1c6ccb4046baaedc739f2e9eb939fe81e18a3e5c2043d38b9c627917e1d5cb8da4617ce9044323f688e24f (by decide +kernel)
private lemma c572 : SC 131727613 132185971 := ck 39 5670 0x663f9e507d66723eba86877bb5a5988e3acbde763d0f07a7f07a92ac27864c89d7339cac1c5dcbf0c389c8a17c2e182f7b22c5417b (by decide +kernel)
private lemma c573 : SC 132185971 132644851 := ck 49 5660 0x236b07452efec07fcb41a362d2635f150f25a0fff5a5198720cbb09edb521f2492f6c0b60515b1762d80d7c4d5f65a86475e89070d7493380 (by decide +kernel)
private lemma c574 : SC 132644851 133104451 := ck 44 5678 0x1610a29b6af1497323001493bebee34314e2b83226c32c5930e6993fe4bdebc196fdb0128672ba375f540d4af531ebff4bdd140962550d (by decide +kernel)
private lemma c575 : SC 133104451 133565057 := ck 42 5694 0x82d783352ef77f9f488403d3175aa98b47a8f9dd902949e4d52c8ebab4866b937b3dd8ba82371beb27b789873d2d5ae90578ebea3240 (by decide +kernel)
private lemma c576 : SC 133565057 134026537 := ck 30 5726 0x1323a2489a3a4a1657040d49f70eaa1c35bef9f362984a47334acb0cb954afb233c4fb3044a9ac9624e3dda56f9a007f8f6 (by decide +kernel)
private lemma c577 : SC 134026537 134488933 := ck 30 5738 0x1325659888f9b233f0851a18ad140341144a7cf1c0d4b6251c33bc3e99515183d62ecba227b0a0196b38a2098803dc3c276 (by decide +kernel)
private lemma c578 : SC 134488933 134951911 := ck 38 5734 0x7e1d354ce5bbfce72ae7c94f4cb7fcf60701181a7566306c80ce8fee2e2a978943f554831479ce11797887f7b8d1bdcc72cd2b8cb (by decide +kernel)
private lemma c579 : SC 134951911 135415799 := ck 37 5744 0x198ac01c43260487c06b59f565ed5909a45974d586d73567d4be866f1f43dd4a77876faaa7066b7433e6c6ffcaae0515e45a21c74 (by decide +kernel)
private lemma c580 : SC 135415799 135880397 := ck 37 5754 0x17f238fadbb2a2ed2b1e4c860d073ef86301e85aac4a6036bc59e14c59fef8f4fa4c3ef2eb41a96ba44534f36749664facd240f53 (by decide +kernel)
private lemma c581 : SC 135880397 136345987 := ck 43 5752 0x3c82f89228961075d5ecee41ba57642fd20c050fab1fe06052e00177a679e2e28e491ca9175c75a41c1509b92df41e1362711f96e4481 (by decide +kernel)
private lemma c582 : SC 136345987 136811953 := ck 62 5726 0x13ddaa2cca6febcbc34fca36e63bf1056b9d77a1d2ad45182e2b70114e4c4f965f9ae070f152e5ffa9ad9dc2e7c4057bc00899bf49865005902a3ff1 (by decide +kernel)
private lemma c583 : SC 136811953 137278543 := ck 44 5770 0x138b822337308d6b21e838df40e5846ce80560ecf0c93023a845447bef98a66dcabe967b060afd5b90d8351487ec0b28ae8fc38f38f0d5 (by decide +kernel)
private lemma c584 : SC 137278543 137746187 := ck 42 5784 0x995af09414f54acb7f424fd7cb4415bd9550007ebf3231a6e33c1108b7627907f53e1e424c9a7849171f5203077e62cab14df8a65855 (by decide +kernel)
private lemma c585 : SC 137746187 138214691 := ck 35 5808 0x47259a9f48416262b679d9af072fa8423003a47a9ae67b0302a8ccc6b7fa92c00fa0c75f232f19561ce12ea329d0bf5617bb91a (by decide +kernel)
private lemma c586 : SC 138214691 138684253 := ck 58 5772 0x155a642b85c6b1fed1d0c9ea97e0f659ee0a125db11e4fc459c197f9ad45b858b4e096e0287ca121b2a2781f479bb851ee23856ee2f6b4132fca55 (by decide +kernel)
private lemma c587 : SC 138684253 139154173 := ck 51 5796 0x3612e0d2a105f505bc3c2700e1c88eec9566c190b98b7a9e1da651e9911ef4f1bfa1ce32c888a41f3f35231b60df32460f7fefd0810de00394 (by decide +kernel)
private lemma c588 : SC 139154173 139624907 := ck 52 5804 0x1007ca2535792a18a7c498c2f038738243b9d4b7aedeb9950529ba076211ba36677a23a2cd2044cdcb23b06f3dad660fa4034a56ee695cb61b2 (by decide +kernel)
private lemma c589 : SC 139624907 140096581 := ck 49 5820 0x1e349f36b223dd2baaec9cd7fd784b7dd47d6f6fdbab5f5edb2aa61a3a88621de5bd288b12d97fd9c205c58903836b8fafa7dc15046d492ed (by decide +kernel)
private lemma c590 : SC 140096581 140569027 := ck 48 5832 0x6c945b25697b0107f6ba0aec93ca186238bc56d0aba68f4a42581c6e7fa1a4471e5de679ce694834889de3bf384eb2c4d990d877e9ac4ada (by decide +kernel)
private lemma c591 : SC 140569027 141042449 := ck 29 5880 0x15254c3d38141de3b166261e705ff9d07ef29eecfbdf8cacef8cb91b38aa2ab75b7551bef30ba471d350534a0065611ee3 (by decide +kernel)
private lemma c592 : SC 141042449 141516803 := ck 28 5892 0x11fb333860fe1ac53837fb28a03c424f1965b988a3124293b3781499586ae1ce5a22c9c4df8fc7d45757f132b1d5bc14a (by decide +kernel)
private lemma c593 : SC 141516803 141991739 := ck 41 5876 0x184e9513201128f2793d70c7c53e0a685d4f431e5ba1b35e1e6e904bb822d9ca5cd9d3de875499581d785fe1e050ca26366ef4e2258c (by decide +kernel)
private lemma c594 : SC 141991739 142467287 := ck 32 5904 0xd6f97fd51c963493fbb9ef192bfac896eace33b0bbe0bdb655abebbdf79dae77aae698a82b62ed329d1f0ae9984da2193e4f (by decide +kernel)
private lemma c595 : SC 142467287 142943687 := ck 39 5898 0x6ff880df9590f63e37cf677732e7a58876a82c34b17203bd74dc8a9769c6d9c314dfe5104ced0fcdf6da54c30e1991e593d740bc7a (by decide +kernel)
private lemma c596 : SC 142943687 143421209 := ck 44 5900 0x19c2dcd4c3387fb2028170ee0c2b9a2ab335b2979816f6f9ac2c0476e464eb5119f276729c1fb8b4b290e4718b29955ae3784474b7eb5a (by decide +kernel)
private lemma c597 : SC 143421209 143899277 := ck 31 5936 0x134f2591d701ed093ec8adbe6e845291c2f108534323e9f8fd1041c120526d18cfc824686b24128113ae5061701607e21992 (by decide +kernel)
private lemma c598 : SC 143899277 144377929 := ck 50 5908 0x6d2e051f4999d8875b633d1196ecc8812cb46e105f6c1b516f8d3085f219a5651bda937386f25e45ab1ca4224a473406e6c12c1445df023af (by decide +kernel)
private lemma c599 : SC 144377929 144857593 := ck 33 5950 0x91fd5afc3f5f4f97fb62ddcac3fcf9013f9a4f42b407e38614e13dcdfedec076278307e98db6456c6cc016edb2177c51fb8c8 (by decide +kernel)
private lemma c600 : SC 144857593 145338079 := ck 43 5942 0x3f39ec90d7384bb939cd17f373c8db671545ca9cd7ca63251c81fc08874c99f537cbedbe999e39975d4debeac685110072598f09b8209 (by decide +kernel)
private lemma c601 : SC 145338079 145819309 := ck 37 5964 0x1aafdf71dac4ddc459605ad72558ac8d29f428687f48301b7e75df12dbe057c5abc92726b76dd3ce53f99de93081f4ef06d6ab8f3 (by decide +kernel)
private lemma c602 : SC 145819309 146301569 := ck 66 5916 0xace81767b4c763aee7d15f3c50314e96022100a0a4e1a75c435756753144683df0307655504de5c0578b5748e1a879a9d351e1e7c72a17e8b03f059dc (by decide +kernel)
private lemma c603 : SC 146301569 146784353 := ck 31 5996 0x174abe5dc5dbf8adf2480a2ac575edbf056db477902beb109025d78b1f7ac6f25ac5a8cb1bc6a2dad26b06ef160b423edf4 (by decide +kernel)
private lemma c604 : SC 146784353 147268039 := ck 59 5950 0x3b677d0e8411b82d49d157b4ca03188b3d02f15711768f842e2b836683b73dba19a96b6e73f144bed727bcc50b9d420ffdbcaed80f66a1401216ad (by decide +kernel)
private lemma c605 : SC 147268039 147752629 := ck 26 6024 0x8774205b8ca157571733ada2738d6451d84b81407e1ae7e098019c4a21a410029cba5e99ddbec6c7810874750e7846 (by decide +kernel)
private lemma c606 : SC 147752629 148238023 := ck 47 5994 0x11f5c6bb084d7e8f5d24be4968ce7af3b4eeb8f9ec9b167bcce898795c6bca29a6fa1dbf191582f709937090bdab96dc962b8064b6c5014b (by decide +kernel)
private lemma c607 : SC 148238023 148724171 := ck 36 6026 0x2aedabc5d2f86e02378dfa367775656898c30b12c190ffbf4b374eba413c48eb0ab0cbf19ece7722f50baad5884d2a0b53706dff (by decide +kernel)
private lemma c608 : SC 148724171 149210983 := ck 60 5988 0x131ea3f6c2a92207dfd2bf94baf17d51ebc0dc7cfc9b2086a1eb7ea45dd43ada71057584480c951a76236d14726dc892af46d2e418d6b2533e5c3b6 (by decide +kernel)
private lemma c609 : SC 149210983 149698543 := ck 62 5994 0x10ede61c66b26fbdea377281454599bff91926d728e112bc824af1688f0a4c03212aeaa90f892e80c36f5b1a4135480dec548a2f2b7237520bf6f1dd (by decide +kernel)
private lemma c610 : SC 149698543 150186871 := ck 49 6030 0x1e3e917b21deb0aff73fd22156f0ba29068d04ffa00ce9b354ca7dcb4a03fe84d485989fa132edc5c82dd64a81e7c91ad2b34320c968087e4 (by decide +kernel)
private lemma c611 : SC 150186871 150676237 := ck 49 6040 0x1a91f574e06214142dfd624916355c875d2bff338142d61c476c72e37a019c720d94b8686098f1ac547ce258e8b6475eab9239e6e020fe0db (by decide +kernel)
private lemma c612 : SC 150676237 151166387 := ck 29 6090 0xf3ebb979b7e283c74c820f7b05e8fedc78c75654bc96b106584b40f40f27cd019d8040dfb1d34700545a3636a9fb925f3 (by decide +kernel)
private lemma c613 : SC 151166387 151657267 := ck 40 6078 0x35b2d1f7e58f325033152aa378b2cf8535fe6bae6744ad32a43a7908b9898d1b15da7f5ee29eb4eae38ed99c060ed195d4367d26a04 (by decide +kernel)
private lemma c614 : SC 151657267 152148907 := ck 41 6084 0xf593a8015eb6511832d2bdb303a83723adaa64a894316084b236bf1fe0cf8f1934d517450fc4f0c96a502e343cf6c57eab29689d9c4 (by decide +kernel)
private lemma c615 : SC 152148907 152641457 := ck 43 6090 0x38eac9bc9de92f8383fc4f23ae9db3e1d457f0fe8d9d16346530e2a383fdd2d59e302131b590c1209cba4bf0887fe71f914fdde4dfe21 (by decide +kernel)
private lemma c616 : SC 152641457 153134767 := ck 41 6106 0x11c7f058c5c51499cc733fd3d20112fc794438a348da013a882fff09a83c04b95ebf9547364bc8930cf1b96a03af46abe68a6118f88f (by decide +kernel)
private lemma c617 : SC 153134767 153628511 := ck 60 6076 0xd43b4b189334da2679a2b46c6b9fabb6bb6fdc6454d2bf6ffa2f5df4888387cc3157d5e312947e5df87ae052ec28ea4398e866cdcd823e5991e72c (by decide +kernel)
private lemma c618 : SC 153628511 154123261 := ck 74 6060 0x18781fadbdf1988f3286c39a54390c8ab1606e3539b2303fd7ef674cd1fd11c3d31dc4c10ea116c35a3651aca6772a04d4361b4394ac4d543360c774c84cd (by decide +kernel)
private lemma c619 : SC 154123261 154619107 := ck 31 6156 0x10d95addea8a9783a4921c5a12b519a5b869b283d4d06a561125b2a0a80fc2266b5835ef8097fba24742a63718bd749fa083 (by decide +kernel)
private lemma c620 : SC 154619107 155115481 := ck 45 6138 0x73257d75c42f250e10ef1858026ddcace20f0770dcb4a010664598953deb3a61ce614344feafa12a3b8a67533c5321678abc80b275d9ef (by decide +kernel)
private lemma c621 : SC 155115481 155612881 := ck 31 6174 0x12ad284243cf6d4be1bcdc727709a2500c1e60e6613b89af3f6869e149e7ae611b8a1abbbae2f8151890aaab203f08c33f60 (by decide +kernel)
private lemma c622 : SC 155612881 156111077 := ck 32 6184 0xfe3b0e02fce3e9cade1b8531af5386b4330ef39cdcecae7268e66b7cf319e2f9ccf39c3edb9b58b69e6bab4a059bed0cc336 (by decide +kernel)
private lemma c623 : SC 156111077 156610079 := ck 25 6208 0xb5c29bba7ddd00e83439b313f50b713f7b542b36683bd445e7f4607ba703fbe043190ae30af0a6f86c1de4b03f7c5 (by decide +kernel)
private lemma c624 : SC 156610079 157109959 := ck 26 6216 0x10570a036effbe4c129f01f51dbaf4cc601b647cbab861464a2d6bf6fdcece1cb43265981f7b0090ea32dd043a8fdb3 (by decide +kernel)
private lemma c625 : SC 157109959 157610473 := ck 37 6204 0x189e0a284993b7d5a341885f4356ccbca57c80ab12af1db29f5edfdf0d35d9541ed52e50bfe3dc82153a823265e5505cabf590c4d (by decide +kernel)
private lemma c626 : SC 157610473 158111761 := ck 46 6194 0x372e2fbe24162d5d7e329b1bce4d4110d2b63ccca040f144c4b94756c15b0bcf609ae343f56593295e580bee594ba61a45aa9720a80469f (by decide +kernel)
private lemma c627 : SC 158111761 158613947 := ck 33 6230 0xa47c5412f4f21a27f7704bdb2d9eb4e0a01a27fd2a289676c112c2b09b57356409281e1073aba6abf60c95c89d1bc6862d2a5 (by decide +kernel)
private lemma c628 : SC 158613947 159116701 := ck 38 6230 0xa75c553233853b95f9f21f83e7d4b7003e52a27314faf9d9cbbd6d3ed132373aea8b878d7130112fd4f9fa84f8205981d55904083 (by decide +kernel)
private lemma c629 : SC 159116701 159620563 := ck 30 6258 0x16931dd9d22f8e1e12c474e20eb3b1f5ba9adcb13a68099a6392941e55c7b3906f96eceeae3f58bac81e642d9cb9e73ca29 (by decide +kernel)
private lemma c630 : SC 159620563 160125143 := ck 29 6270 0x9f25cc8730754bf6835ce5e2cd7d752a258e0bd6c26f7ac74d748dad55a0dd6b97c6b19c14fa03a29e83b529e98ae13b6 (by decide +kernel)
private lemma c631 : SC 160125143 160630429 := ck 44 6250 0x13a12b55b36e8e4bf1fc1449df68bef24142a1b3fec738770dbad06ed11ac9ada919b09191d7d33894b07b19379c918924b26f73bdcc2e (by decide +kernel)
private lemma c632 : SC 160630429 161136343 := ck 35 6276 0x50df000629500c6516832524626fb08fe56cb6b612bc8d690bed4e7fa14acb47b4af4ad951b0c2814277bd1b3bc1e505d42e351 (by decide +kernel)
private lemma c633 : SC 161136343 161643059 := ck 48 6262 0x6a838e249a56a0cb6b478614b8d854b61f5669efa52b7bf777d6e10cc69ebecce32445e469365092aaa5197cfa99bdea17bd28570feccd25 (by decide +kernel)
private lemma c634 : SC 161643059 162150887 := ck 35 6298 0x2de219a430690d35dc56a5451e393268507a3b5c18d4ff90d6ca3508c865f7ae76a62021bf77107700f030ce658e91196f6abaa (by decide +kernel)
private lemma c635 : SC 162150887 162659191 := ck 54 6270 0x1210755ce02e317c6651bf53880499b3a54f89c3b825c2355df7ea27166fd1103567e318b47f777b09f6fbb951d23113b25a9c644f3e57653463 (by decide +kernel)
private lemma c636 : SC 162659191 163168207 := ck 53 6282 0x4b3304cd68c1ab6608141bf0fae24723985641c6222acd2b36a6ebefeb9a7c2fb3a36e0cfe1839c53f0a4e116f707e7b332aac8a8ffa6c0a958 (by decide +kernel)
private lemma c637 : SC 163168207 163678399 := ck 32 6334 0xe773fe7b9cd0f82e581ab731cee2dc9e75bef2b435f7cceb92e5df7c6752bf39bd6239da092bc8344df717e6967b730ce86d (by decide +kernel)
private lemma c638 : SC 163678399 164189063 := ck 35 6336 0x3f410882df6be74ae0952ce0c83546c33ac186748c66ca051ef4590ec15ca782555a65690afc052b45004f08abbf5c4665a5c06 (by decide +kernel)
private lemma c639 : SC 164189063 164700871 := ck 31 6354 0x123006b4182e6391d016ccef5bf1b1769db0183509e4cee2d9775d6a7572f77015d2a3f782b999fdb871fae833a0cb1d47c2 (by decide +kernel)
private lemma c640 : SC 164700871 165213311 := ck 34 6360 0x6f7bc437ed13d96944c8f96d6dd8c238c578692cda38b75ce0e71e1273a2786b65e3834c721effaafe64fd83e15e226f850822 (by decide +kernel)
private lemma c641 : SC 165213311 165726647 := ck 45 6348 0xa29a2c61676cce7cfd5f2df869fb9a0c7cea73eaf0c0fe1bd08c452a4a5fdc9d9749e084ad7965cef2db1b9bb15a16dac53c2861186288 (by decide +kernel)
private lemma c642 : SC 165726647 166240771 := ck 34 6378 0x67efcfb50d7d7df3a8f72960fd8074fcd162b8461aa77259c74c3a921f67e6503be206a663e472adcf8c53519511beed09811e (by decide +kernel)
private lemma c643 : SC 166240771 166755311 := ck 40 6376 0x2f2035942064cdbfd426716671ab51423863a35e615e2c706a67ad3d131148a8c4a4411ba3408111fdebd4bb94fa210df1cf3a49483 (by decide +kernel)
private lemma c644 : SC 166755311 167270839 := ck 41 6384 0x10842549739a1397c703e3b5697823e062a84bbb730b0dc3f029cb340046abc6d0e1f6b8ae0381b4d3156fb9ad3a421938ddb987e40c (by decide +kernel)
private lemma c645 : SC 167270839 167787307 := ck 48 6382 0x6e8ef731ed1438e869495b13a174af81d773338afa8437b61252179360ea45a06512835867578c84ececaaf2d5e19a318543788ac947e758 (by decide +kernel)
private lemma c646 : SC 167787307 168304541 := ck 40 6408 0x29cc60e5840c1fcea9340a23ba567839b1390dfe5866c86572581f2310070683dcae6dd523f8de74516e073773f7bca5dc4672de7b9 (by decide +kernel)
private lemma c647 : SC 168304541 168822491 := ck 34 6428 0x3e18bdcba2300630707561003f644a7af565a3255876dca8b6eb1d5bb41b8459f5100513a9781c7b814499ddc90e038c56ca14 (by decide +kernel)
private lemma c648 : SC 168822491 169341017 := ck 57 6394 0x5a669bb92f2da94700ad74258c5276b69db89dfb297fd0d190c746cfaa87685a7055bf1f6d69f95e307d6c15a2e8fecfca8a1c801d4e2af79599f (by decide +kernel)
private lemma c649 : SC 169341017 169860203 := ck 40 6438 0x352886e31d58af7aaf36180beb9384312b364973cdd6ed2af8316662bd88bf57d53fd739b66a2f17e5f4b2d1f44e617ccdfaa927fe4 (by decide +kernel)
private lemma c650 : SC 169860203 170380517 := ck 47 6434 0x14a07b212e772b78408ae0cda27fa5f3b10425301aaa2eac7cb73ec3f0a21ffb1d005096a2d5e729c4c4fce2c1b6e47e2aa228b6ee79e629 (by decide +kernel)
private lemma c651 : SC 170380517 170901967 := ck 35 6468 0x25189e578a61413f537006226ec8433d94c4e1f8ca306e905b1eb74abbdd85e2202f5361769d2c9575fb56c1fa99b81e582c9d1 (by decide +kernel)
private lemma c652 : SC 170901967 171423977 := ck 46 6454 0x3799eddf987caa403671ca695b1aff4f9b94a1f24e725730de7576ebb494fb65cfadd841876ba771d9697245313e9abee41168982e8a5b8 (by decide +kernel)
private lemma c653 : SC 171423977 171946783 := ck 43 6468 0x446a8d18ff3a4cb344240f5bf9e96036f48d41e72c93eb0a5fe72db77c6863ba912a3d60c55ecf61e3f1fef1e96c0636e5a30e91d9293 (by decide +kernel)
private lemma c654 : SC 171946783 172470439 := ck 43 6480 0x2759469cc8462bc0fa58c343ae8d553bcaf0eb2d8b1349fb50ee365fcf536b9c6e808d333e396cd9ad820e7a94913b4bf23bf6c683f70 (by decide +kernel)
private lemma c655 : SC 172470439 172994851 := ck 34 6510 0x78308b4d0407205b388c3ed47ed08be66ffe3d6c860eb2d964d2c00b719371d0bbf0c8e52beaac4fe58d7a14e48539e53ba49e (by decide +kernel)
private lemma c656 : SC 172994851 173519873 := ck 49 6490 0x23a32537edb70cc7b809c505f80b44c3114fc4d8f7a9a88c9f8857d04747db87dfb98781ac4d058ca2811d3cdac8e31ff45f04b9b34a6c55f (by decide +kernel)
private lemma c657 : SC 173519873 174045793 := ck 44 6510 0x1a61109154bf2ed30a36e2aa4d1bfc3d69c96e1fc213b9334db122cd01832361b1c92bf8f0c2d5f40556565d381a4ebbb0d74e03abd959 (by decide +kernel)
private lemma c658 : SC 174045793 174572603 := ck 42 6520 0x934973d6c31e76db0a49de166f67dfc97afce3557f1c68c7dffedbfe640527c276d28d20474c82239aaccadba98b887dba4dabf250db (by decide +kernel)
private lemma c659 : SC 174572603 175100411 := ck 32 6552 0xefa5e383d7fdfd3c77f8efb9adfa55f35f7dfa7ac6277e740deb714e6e5bdeebaae2589d777a9f59d4119c6f77ce195be6b8 (by decide +kernel)
private lemma c660 : SC 175100411 175628753 := ck 35 6556 0x401e7f8e8057a43370eb19015c51b145f0d1ef0a10f286d2c3fb5209aea372edfe2a703cd5d29a2346117dcd3a1de21805ff801 (by decide +kernel)
private lemma c661 : SC 175628753 176157953 := ck 48 6540 0x69f8ee55718361bff94543b845468a03e9b8eb217ccb6d0d159b058f1fbb318496d3185e34dd6e4aab7712b6788b5c8b78dd77a771d2b00b (by decide +kernel)
private lemma c662 : SC 176157953 176688059 := ck 37 6572 0x1962e2d97fe474a0fa0b18440c47fe7bbed6b8b0913b6de3661d84d488f03b8fffbcc31b567a171f9606806e49b3c4e8392dad92d (by decide +kernel)
private lemma c663 : SC 176688059 177218647 := ck 43 6570 0x3c7116531ae265802d111b2eeaf46263c371b418128c093f2cb8ce6a39b8342fb8504cf38eeeec1f66d754a611937625634f7146235a4 (by decide +kernel)
private lemma c664 : SC 177218647 177750137 := ck 35 6596 0x4bb752731e223fd77892966daee3f6474f98812c693f35efb3b093b71970387cca5ab6e1b71c9a6ae54e3d1a7d7cedb55d307cb (by decide +kernel)
private lemma c665 : SC 177750137 178282561 := ck 30 6614 0x12b0b45c155d683debb15bb616a283cafb34d8d36aadbece861c1cc44b500ec2632e4fe4325e3e7146bff982b2a546b8d58 (by decide +kernel)
private lemma c666 : SC 178282561 178815529 := ck 58 6570 0x1650a7bbfde487ccbd1adf0e0b8d3388630b175eb846ae72193c3a278329de3b1cec6d553f76c42e372abbe07b26d82bac0c0dab2a83b7896e0517 (by decide +kernel)
private lemma c667 : SC 178815529 179349613 := ck 42 6610 0x9b08c02f4bc6a897e346362ceb5ecc5052652fa9d888be448e49e75395b8cce93bef7a48eb54f122629ffbe839a1dff3392f5fb4f340 (by decide +kernel)
private lemma c668 : SC 179349613 179884493 := ck 32 6642 0xecfb9f6d7e4ffbbc7fbfba5f9c776097bdc1bee9cddf6c777be6d9ade5dcd62146bb1bae6bbc571aacb1991653c3e96aedd2 (by decide +kernel)
private lemma c669 : SC 179884493 180420113 := ck 34 6648 0x597a0a2a9244c0ee6dd07787593f29f6a7c637aa0b3450745dc939b402900bef059b66b29e98b4fade275ae970e94c63638426 (by decide +kernel)
private lemma c670 : SC 180420113 180956423 := ck 31 6664 0x1300dedab5c55a4141150228997f88381fdf42f9ffcedacb4c93de11035dd7635d7afc7986c914bc7fdab1ec070ed9b3eeb (by decide +kernel)
private lemma c671 : SC 180956423 181493509 := ck 43 6648 0x2c08980a482a8617f187e5da1a7cc3c9c72cbc0dd641cafdabd182e49855d0d9f19ec89c32a7ae79c8f7a6e5e163dfedbae690f5f48af (by decide +kernel)
private lemma c672 : SC 181493509 182031389 := ck 48 6650 0x5a02dc9a3d05d9f01ea858b40c521bff5d38acc20d6bae81f23576bddf17911d31b01a1222ab67d04826dc4f806c3318b2dec8600dd06940 (by decide +kernel)
private lemma c673 : SC 182031389 182570057 := ck 64 6628 0xdbdfbcd7f97ee78f3effbff8e99df3fb4bbcf80f7ef79f75daca3adb5f2ff1af6bf71c31a35cf4e33eb1ef07fabfac31efab78b74ef6a71df6df8df4 (by decide +kernel)
private lemma c674 : SC 182570057 183109513 := ck 58 6650 0x15e69d7f6b7e2319eed97f9e330fb48968188ba0d858b7fabb025f733142690b13975dbfc5cf0c8b53d2a8a3fc3395ad5d1f412c11f9ed9a2dace6 (by decide +kernel)
private lemma c675 : SC 183109513 183649967 := ck 36 6704 0x2b9b02cba41e316676730a3be8f62ad4561b534829288e02551082c7863277c0b500605c28783cb8e6b04ca76f041c4b035cf72d (by decide +kernel)
private lemma c676 : SC 183649967 184190917 := ck 44 6698 0x15ed75f7051ff91f6d000f8035ab54a190c8ba7487590a42e02e85a313aa094d19a57e34dc19c5e5404a17769184c19e62f0bae6482b0d (by decide +kernel)
private lemma c677 : SC 184190917 184732759 := ck 28 6738 0x15d48fe0174e200aea4b3a9d8c770bf6e1864100c1e73177b075f5f8ba612ba6e42187aa7a9466b0742afb06ff928319b (by decide +kernel)
private lemma c678 : SC 184732759 185275487 := ck 50 6706 0x94cc46447fe5c8e8e05157f6152405561f17c28a0437cfaf9ae297c1895e567802d9d6da4a9c9cda2690442577c5e3ffa222b69e9a5bf4eec (by decide +kernel)
private lemma c679 : SC 185275487 185818877 := ck 53 6708 0x4862032d572cfb8c8b90ba8ec4b47d0fdc6065aae034186818ef57caec8daf35261756b09a14a2df1a30f02f66a3cedebf54a79d016c918ac6f (by decide +kernel)
private lemma c680 : SC 185818877 186363283 := ck 43 6740 0x31741d3710e56e7bc4e739b9b3c266fce206eedf3177e5127b9cfdf4060ccaa46f54367c812e5364efd6ed25b03536bd2315bee8f27f1 (by decide +kernel)
private lemma c681 : SC 186363283 186908411 := ck 28 6780 0x16ef53715fbc85f1ad4bbb92a938db9a2f54f7321fa3264f7538875887fa5407f4af819dffa6851f56a517bd95737fac4 (by decide +kernel)
private lemma c682 : SC 186908411 187454417 := ck 39 6768 0x71c7cac5f64fa978b8718b61984e7eb80258191c61ebbd739bb8528ff232fc25e425ec1b78b5975d7e4f384b7572cf6b7fa423dc79 (by decide +kernel)
private lemma c683 : SC 187454417 188001161 := ck 43 6768 0x34ab7cb073304e7d74a55e704eb11b6c75fa896959ba2c23372692bf7f5e3da36195cb017a809d3787071741f2190d05737b1e3e69e58 (by decide +kernel)
private lemma c684 : SC 188001161 188548597 := ck 36 6794 0x1924b4d04cc5b4b298dd71650f70a6938aab2ce958e76bacda79592215d673e39512249229d3e59df68161a568e12d4758ac5f0e (by decide +kernel)
private lemma c685 : SC 188548597 189096833 := ck 45 6786 0xa260ee40eea424d1887bbe2be92813f22cddfe1aa0e62aea9e31e83b916eb452dab83704891aa2bae4c33c2f55b574eac58cbb6b972c8e (by decide +kernel)
private lemma c686 : SC 189096833 189646103 := ck 42 6800 0xa5ac93434a5b2d0684304ea41186a108a3e18f7b53b4864cc334427a2c6957524fda432857d7833f8102c559986b7efb92cbf81a7678 (by decide +kernel)
private lemma c687 : SC 189646103 190196173 := ck 44 6808 0x17cc92941e64ec4cb2ba353dd3c15f5d26e81e5f873324f1f53baf9025d049932b7cc6d0deea304c5e5c361ecd47cc5b8e16f35747f39a (by decide +kernel)
private lemma c688 : SC 190196173 190747003 := ck 35 6834 0x4ed420ed84878aae752b18a564b8ab29cfaf075288eaefb42d3d3e00c9b4701d0d8e674514a1d6d13d5d006a3bcb308ffab88dd (by decide +kernel)
private lemma c689 : SC 190747003 191298227 := ck 41 6834 0xb32d67f497a39b2d04d18a73bcc238680372d740f045578ea6cae22966595fc260c472a3fb693259088e3d10bde1da9f247532e603c (by decide +kernel)
private lemma c690 : SC 191298227 191850781 := ck 35 6856 0x49dc89273822287716d1f3a3c0edadead0bb2f56dad26b50e25100c8e8a5102ef85a653887c4b7f5e26e2bcf983572c6d3d5a51 (by decide +kernel)
private lemma c691 : SC 191850781 192403819 := ck 50 6834 0xb271f27b7ba0e8dd111b3880dab77d960a51ae255deaadb57d52db9ec9367705c45cc46250cea453db0c448f2f784eba35f3fb8f7d2f24fce (by decide +kernel)
private lemma c692 : SC 192403819 192957517 := ck 50 6846 0xb4a145b76d17e23c8b9cb7774e370b5ebdc909bcbe73bf660084a8550d0f76495708ac761dc7529604edac724702090a6ac472106ba57467c (by decide +kernel)
private lemma c693 : SC 192957517 193512107 := ck 44 6868 0x11b179fd117dd163e71bd95323b82ef2a51891cc88d6391c99414a1c1a014c92e964b56c6dd731600219d97598ad99616f69d075fc51a5 (by decide +kernel)
private lemma c694 : SC 193512107 194067847 := ck 36 6894 0x26e51ae360a5694a7056ad3d5f42e6a7621a426a0765ddb39d9f3b693a42ac08cea8f2485339e7eacbdc800210b8b3bb4585918a (by decide +kernel)
private lemma c695 : SC 194067847 194623987 := ck 55 6866 0x5a75954f35957258ad122b23eddba5e58658148fc628905ae9ff66e4d0cbebaba506a3058c109cd424d2d7171fa3188e24a03eddf766a8b694d2 (by decide +kernel)
private lemma c696 : SC 194623987 195180971 := ck 42 6902 0x36901aa3080344614c928158ad776466c25792b804e2765cd71f06fd4ed51b537a23e969da0075772f431f116b5f73e3d11488b832cd (by decide +kernel)
private lemma c697 : SC 195180971 195738701 := ck 47 6900 0x12db18583825f9ed1e5636c0036b1dc7199dcc09b8c158be30ac3060eef9a2199e3dbd1481053c51842eb0278c8833ba2a896fd3a2fa6b63 (by decide +kernel)
private lemma c698 : SC 195738701 196297429 := ck 35 6936 0x473fdccafe57bfd10a6e18748e6b94dad4760d0cb2c5c778af37c0915a68a8cf561696f7cc9c5a4bfb75efd9c4939ce58dcc36e (by decide +kernel)
private lemma c699 : SC 196297429 196857013 := ck 29 6958 0xe85749dbc0a9f3ed5414e0bb02c7b1710c0ce5dc0d27b4cd2c0b5e60c1e33d34b95c7c62d3ba2f94d4d6ba782667e6e98 (by decide +kernel)
private lemma c700 : SC 196857013 197417063 := ck 60 6904 0x9c3017df81b34eb74f7e775ddc97c61b4a734b60bfb423ddda09033c46d38240641071d49f4f24abb314eaa2d105caece6880ab395ea39d929cae9 (by decide +kernel)
private lemma c701 : SC 197417063 197978153 := ck 39 6958 0x6ef07ad854c8624f9bbdb9419176d5ad4351bf36b37fbdccfee72e1cb790b638dc3dc39224c886bb3d3380aa1114fb6622829323a9 (by decide +kernel)
private lemma c702 : SC 197978153 198539947 := ck 31 6984 0x140ee435d693078cbef8a0ca5ae64755fb3b56a787a774c9f5efff2dd08d3d7928717cda1c6c8ec3ce3c4325ccc3b177082d (by decide +kernel)
private lemma c703 : SC 198539947 199102573 := ck 37 6980 0x17ceb690ebb0d6f0cf078b1a18c8575cfb433402f775e6b1270b26c2fb693552cd06341690ed9a71784377a820398b7dbda4e4d39 (by decide +kernel)
private lemma c704 : SC 199102573 199665659 := ck 61 6942 0x57ce62aae4b1e9b66907c24e5a3abd4582e5d5d17522311136069e847222cecdc501decc4fc770880d374f737136c8b80b1c2d8dd769b7cd8d11d3f (by decide +kernel)
private lemma c705 : SC 199665659 200229817 := ck 48 6980 0x5360be8062c3f3044106724179ec498a8cc826b431f3c7ed2925d3bfe08f91f210971f183e230226c4dbde19aca0e0cd52fbe003793d77aa (by decide +kernel)
private lemma c706 : SC 200229817 200794567 := ck 40 7002 0x35cdfc881674dc5b979082c16b1ad0dad8aace807526052d75d4e8cc8565b01c1c85c4f730a7f865eda0458f38cacce0dcf24f8285a (by decide +kernel)
private lemma c707 : SC 200794567 201360281 := ck 46 7002 0x3a96dbb9a28923b4b9db780e81892baf1f9265b1d074e5d7d5b302c3a090fc07cadfe3ce344091a975829ffb65e242f92a1c7135c4b01bc (by decide +kernel)
private lemma c708 : SC 201360281 201926861 := ck 42 7022 0x8c93e466aaa3a7218f52a7956257012aca3ef081b325418b5067cea49c841081a24a1c4ff0cc0db57be2b819b18ef0141ce8372beecb (by decide +kernel)
private lemma c709 : SC 201926861 202494223 := ck 59 6996 0x600220101a6adbd1ebe311fe67c3a6b99b5039f1466d2d9b5508d79f57cba602f928cf8e3c52115d27dd3e5dce5ed9cadf418d2885666a7afa1063 (by decide +kernel)
private lemma c710 : SC 202494223 203062109 := ck 71 6984 0xd4d2f7aad490ba929a336eac9a6d7e7c6103e4d7820494b04707f8f94daf2816b1bb5bed03f097dff8dc36d05575205fea179db15061ada1371903634cd (by decide +kernel)
private lemma c711 : SC 203062109 203630941 := ck 45 7044 0x486aaa757f1fcf749e9a7c97648a700fc51e241ca92d51c2ffc1e66bcdf0117a0c9a907c36e27ead2239496bb362aaa47babb13f35ece8 (by decide +kernel)
private lemma c712 : SC 203630941 204200863 := ck 37 7070 0x1aafdfdaf9be736ec47f46c3048ec1ab7ce11d853f26da966b0214ff40c3fdcf51d005b60df672f00fd5906f626f7a69d218a53f1 (by decide +kernel)
private lemma c713 : SC 204200863 204771583 := ck 47 7062 0xf5945a4b5df4c5834993ed9986fa9d4e376b96ede61913757beab806b4284a188a86d7617cee7184551a8305e3f5b3ce1fd2387a20778fc (by decide +kernel)
private lemma c714 : SC 204771583 205342981 := ck 36 7094 0x304a41eea44a3105fac0712c2bb9b4a8c7085e9740ea5604ccfe988126721f16b5a297a6d6c54b48a7abfd2e43e2249c821b40d9 (by decide +kernel)
private lemma c715 : SC 205342981 205915253 := ck 42 7092 0x9f0b37685b0f60641d8ff37ac5f4e16d28f1002d09e29ecbdc78d3660d507911721f207dc95758a7bab9b0617d215eae1b02a1f52d99 (by decide +kernel)
private lemma c716 : SC 205915253 206488421 := ck 34 7118 0x2043d3916695446e41176077af0ae94795371d3b98e7e1bd2913ef4df0d3d7d5f78f9b091f9824ea6530cca74d91795785d238 (by decide +kernel)
private lemma c717 : SC 206488421 207062293 := ck 32 7132 0xd665cfddbe7317b9db58756ddf411caeb1dc67afb673ccb95bbeee0b9d33d4f9336ad5a02d3d6331ce76ecbe1a94f58d2a45 (by decide +kernel)
private lemma c718 : SC 207062293 207637037 := ck 45 7116 0xa2dc0fd9d9c4ffdd2852d2b02d883973cbeaf10b4ea60f94d68329eb718475a5e3f53e80c071612b0b39fdf89955104a2e60cd9d0ea2cc (by decide +kernel)
private lemma c719 : SC 207637037 208212553 := ck 46 7122 0x34a2d73da4049f6cbbd7d2be8ff4ab3ec022cdd6e16774ae75514e732a87e796742ba85dd378d39c905f9a489e529d9400e0ccccedb502e (by decide +kernel)
private lemma c720 : SC 208212553 208788623 := ck 60 7104 0x15113b19655bf814f247dcd575c2ffe6060f26c81f45a099dccc460bbbc61d3c06c3f33cefdf81952cb29e83527db85b8b208cdddf1b431799a44d5 (by decide +kernel)
private lemma c721 : SC 208788623 209365789 := ck 32 7170 0xc7bdfbaa8ce5fc9e49d9783cedb3754f3dbecebbc2fde4f95dae2b8b6f77cbf7dddabbdef1bdc611de5d8b5f374e372cd6f9 (by decide +kernel)
private lemma c722 : SC 209365789 209943913 := ck 29 7186 0xf5e78ea7e6238756968f3b81fc858b2fd9422af21cc5397ed475aef94c3c757ba26775d4356b964600e3e3ad925d36562 (by decide +kernel)
private lemma c723 : SC 209943913 210522791 := ck 36 7184 0x302f76799984d085507083a1ecbe85d643df6ff6c1fd8b2472c13aa5012b7d4015b4f2cf45be881ee0932cca175ddb02057eb7da (by decide +kernel)
private lemma c724 : SC 210522791 211102337 := ck 26 7212 0xdd8e5eea60a8acca862f4127e2e295432383dbe0e6fad723baadea19f6f329d71dbc5ad029624f9380e5b6efa1a2a8 (by decide +kernel)
private lemma c725 : SC 211102337 211682533 := ck 50 7174 0xa3959d0c15e2f7335bed8b3ea790009ca0576d012a77bbf2117f8db67fdc2391651f646a46dcb5ac5dc4d76161c7b69e862412ceac4a115a7 (by decide +kernel)
private lemma c726 : SC 211682533 212263741 := ck 34 7218 0x77e40a0bbef2ec594c2beb6bc46237538f1be3088c2c4f60815ed1a905e191fe9e51b2ed527e65a675a9d662f7c99370a35b38 (by decide +kernel)
private lemma c727 : SC 212263741 212845691 := ck 42 7210 0x8a000cda1a7a94b725cce55395f824508b498b2834f807d0999858a99218cf1ca813e9f44d67622c1350338401ce289a2c6d52f984ee (by decide +kernel)
private lemma c728 : SC 212845691 213428381 := ck 37 7230 0x1ae1f8bb1d187bdb7944dc63b112205c2dfd13d41b66a6c570ef44bf5175ba6b9770743451329e18c03bb3fa0898a95715fd0e3c1 (by decide +kernel)
private lemma c729 : SC 213428381 214011613 := ck 49 7218 0x205f94b5d9da5c2f285feef9faaca43d250f36cd281d76c1251ec8c6b3816bb748bcc3a06456a134cec3e543aeb9b8b3fb8a7f256a3658670 (by decide +kernel)
private lemma c730 : SC 214011613 214595741 := ck 62 7200 0x12de09c065d203bc0dc37e3a6458f1f1414dc19a5f74c2f837ce5c616583445de71ad193045d5b514f24afd3ce6f3a918fa21691ddbd0f1880a30a77 (by decide +kernel)
private lemma c731 : SC 214595741 215180677 := ck 37 7260 0x143775dc8a47339e29a768f9a35331eacf4afca40917fda3761900f8ba78324aa8dfe70fd6770c9e282b88bd1cb450476ce388fdc (by decide +kernel)
private lemma c732 : SC 215180677 215766743 := ck 41 7264 0x184e99a9ee65c01bfda545a8637f18b118f78d4631b68033f56d88f93f9cb02c6bbf7bfdd95670122d29d98042fd49d9b2cdb4f67529 (by decide +kernel)
private lemma c733 : SC 215766743 216353147 := ck 53 7248 0x2bfbd65211183cf5c048cb9aef9f9c018c82e4c95f8cc58e18d4c77d664ab2860c8f596b1d4add3b5d9885d23238fc8c671938c7ce7ea79e1f6 (by decide +kernel)
private lemma c734 : SC 216353147 216940291 := ck 68 7230 0x6749dc0db2ff3d20f5a9951e6c68c3cc3df84ed54cc0dd07c6e9651f4e411e2d3741d9545d5426dd10e3bf30079d1790d582268de5efa66f6b1188072d (by decide +kernel)
private lemma c735 : SC 216940291 217528601 := ck 33 7308 0xaf56461fad976be23add0c7d127bc2fcecf9c08f1616f6a7c58b802587a3afc1ceccfd7a64081189c45cb74a26cc1dc65c5cb (by decide +kernel)
private lemma c736 : SC 217528601 218117743 := ck 35 7316 0x454be834df2747979bc131c758a81000e7e83a010f7038a106bb27f521f16a5e0eab1494c91fe832f94a3b3851fac7ffc8ab0a9 (by decide +kernel)
private lemma c737 : SC 218117743 218707607 := ck 36 7322 0x1ff09a5fe266c1020e2d759b3dae47fc18e58f75f3021a4d4e2b4b91aacf7820bae6c6a3522c89c7a5d19118970509143d504d72 (by decide +kernel)
private lemma c738 : SC 218707607 219298159 := ck 43 7320 0x3314fb922e2d0ea710083138cc148a4f87c8bc342392a8ccb1d9d3a8de38ef112f1e8b42138448ebaad198f39f8682dca49ef14f44b14 (by decide +kernel)
private lemma c739 : SC 219298159 219889471 := ck 31 7350 0x101b83a23259d869a5c4ba199f3e9da02ff86ba71b9ef2fee3a0785c0f5988df732d47d033f616c158444194cd0f6023de1e (by decide +kernel)
private lemma c740 : SC 219889471 220481713 := ck 39 7346 0x635598aa3a8721053585687b64919c1e6f6323908fb7c22db160ff1f7211f893c3471a67f7f95bf5f76fa07802b92f4df30373c62d (by decide +kernel)
private lemma c741 : SC 220481713 221074837 := ck 32 7368 0xf33d5c63fddd9c0c429b97377e6bdefebfbf76bc47bd6aeaaccaed4ccba9c6f72d9fb0ee38f8e777e3e4fc635cbef91ce314 (by decide +kernel)
private lemma c742 : SC 221074837 221668501 := ck 43 7356 0x3afd85cac28360d9e71ac058b2c8d563ee84e2ad3537bca001cd1944641343abf9642999afe3a3a43305bead19170098d2f43c10d8ba0 (by decide +kernel)
private lemma c743 : SC 221668501 222263201 := ck 33 7388 0xb35476d372f5e4383f2fa24ec2f796680af62636e626130612f0aa2ed89687da4ac1f0e9f1cbe24703568b732f9d93dfb7206 (by decide +kernel)
private lemma c744 : SC 222263201 222858611 := ck 44 7376 0xc3d15b9456fcf4dde024a3c6781170ca53754b228b5671c217d86dee77a1ab812a5607f8bfbeac1a9b8eb0cdc70fb97e68db912b39480 (by decide +kernel)
private lemma c745 : SC 222858611 223455091 := ck 32 7410 0x869fbfebfdcf71fa8f5efe0b9ef2f5c6f9ac02ddf72fbde37babf7cc3299ae11bc671b4e2bacdcd9deef8c6715a965b96f19 (by decide +kernel)
private lemma c746 : SC 223455091 224051957 := ck 43 7398 0x3fb4d6d3ab601ab3955f7389f1c001fc6f3d379cecbed93c20196fb9cf721182cda35da7de89d4542e488ec4730427054a0366aa3d0bb (by decide +kernel)
private lemma c747 : SC 224051957 224649683 := ck 44 7408 0x1aa884bc2c4efe39d767fa3136d56cd5127bfde8c371b6b7e9b784e622fbf18f3e6982e5f24bcc9cb0bab89104db9b01612c1a8423d152 (by decide +kernel)
private lemma c748 : SC 224649683 225248227 := ck 46 7412 0x35c9a403e478952b751c7697724e58d53a175f42d6223d80eba2269ce5f5f06a38fd29ade6fe1b185fb959c067d70ff4f0fe20dcb645678 (by decide +kernel)
private lemma c749 : SC 225248227 225847597 := ck 44 7426 0x19b96445534938d3d9e2c177e461a1f933d39dfd9f183e9f64bcb7b70c6fa6706767df1b1944c6fd753c76c4470fef5959623431835315 (by decide +kernel)
private lemma c750 : SC 225847597 226447721 := ck 81 7362 0x88b34bf25900146a183edd7694c1c3f0531b0a9ec76e325def70f47ec1a8dbfe1dcd0659db6146941504f8a46c81af493dbdbe088bff6843e4e68d06177f02e (by decide +kernel)
private lemma c751 : SC 226447721 227048609 := ck 51 7432 0x354990a373bf1de32fd9a624b3fdd540b2738576b7b7e1f67cf4ccead51e07e5a40cdce05c7870b8f9e2a12d8824ad4ce1f6e78e6224c24e58 (by decide +kernel)
private lemma c752 : SC 227048609 227650411 := ck 41 7462 0x12e48fd06b638df2721ed47b7df2521c39cbedf095af3681e7689a00625a7798b2655e5c21ef10bf880b3f093eb0f60d3f30b25f7e25 (by decide +kernel)
private lemma c753 : SC 227650411 228253243 := ck 27 7500 0xe581536247334fc37e5ea91d469f4bab15d00147ae61fdc46942e4565f6d81bc7235def566c771a4c4d36aa3e612aac (by decide +kernel)
private lemma c754 : SC 228253243 228856613 := ck 38 7488 0xa2238c362821595dd42b3cc1c0f432954a903f8038fa117d389873ddf76380eb055a090137152225589ea6c3e10343aa49d5735bf (by decide +kernel)
private lemma c755 : SC 228856613 229460867 := ck 35 7504 0x32acd2106471bbab71cf5eccf50251a61a654424c9f784ad75a14c111834659c57035e10417576683c5aa9eba252217d9b78dd5 (by decide +kernel)
private lemma c756 : SC 229460867 230065769 := ck 42 7500 0xa6fcae40f56087e3f28c7dd83d51ec961637c9c1fc3a29f06207471c598f996cc2c433d477c37a8530bc840fd5de1db949a00b20b6ba (by decide +kernel)
private lemma c757 : SC 230065769 230671697 := ck 30 7534 0x140b53e939047d1e7aef955b6c32395b2c39939e4923e3cfd65f4812cfea7f775e5f1ca74fe483f86ca452262193d495cb3 (by decide +kernel)
private lemma c758 : SC 230671697 231278401 := ck 42 7520 0x9f20befd7d9432f15bbb3aa464278caa75dbfa84ab051d01cda29c66c9eecc6dd87abc2f3907a4df0e6602388d57140cb41e8800d4f9 (by decide +kernel)
private lemma c759 : SC 231278401 231885569 := ck 49 7516 0x14806bbbd8e27b2975a54859cec72ef40c5e34f3083e2da50dbd51e598ac11f40cf63a1ee10dad01b9edbbc8bb43c126a7ee04892a84da7c0 (by decide +kernel)
private lemma c760 : SC 231885569 232493431 := ck 41 7540 0x183d980e8316d6d4cb0a0a2f8151a75633753670667e5dc940b797340c53d7ad1954da1defc44240bff9c11f6c679c1b05344d8017c3 (by decide +kernel)
private lemma c761 : SC 232493431 233102413 := ck 48 7538 0x6399bd20277786bfc1ba6e1dc789b117e118406527889bcc32f1d969bfbe9998b71ce17b97699dd1338a3f2a91f52f438f86323bc4d7a5c0 (by decide +kernel)
private lemma c762 : SC 233102413 233712359 := ck 33 7578 0xafdc7b055e631a60fd703782246c2f2abb7bb8be17a53da601cbccb2737bd91566255cb910f668b337aa14478c8c67e1dbe5d (by decide +kernel)
private lemma c763 : SC 233712359 234322909 := ck 41 7572 0x178d13c24f2d69c5bc5dde58f14e1294c98f121069b6acc4abee284fd2ad1309f291293aaac9e5257774e6f4d293a43745489aef1a5b (by decide +kernel)
private lemma c764 : SC 234322909 234934333 := ck 40 7584 0x2105b928da180053dea7e2c1823b611fbd49dfc4ae81d422abe84084a8d77d0633771549113f75fde6e74fe3c2640349c57b2a40fd8 (by decide +kernel)
private lemma c765 : SC 234934333 235546609 := ck 37 7600 0x15446bf6f08138427b8a454e284383423f098d0086803707a06e784e406fb802df39505028c3e9b0846e1fabab5eb81fee070b0a6 (by decide +kernel)
private lemma c766 : SC 235546609 236159459 := ck 59 7564 0x6009308e7714d6391dcc75284aece108c85f342f5b6e06cd57138d8b5d5f4bad5cb570d68c709f83610c2b2f495fe2e2cc0a56671986a0101c35c7 (by decide +kernel)
private lemma c767 : SC 236159459 236773283 := ck 52 7590 0x10630a8f748da74907669b95e17d61b2bd45b48b8d8ed67ba9ab63466cdb48a3207ea495846788ba2daef230372c761e8d0b3b5b065a42ee922 (by decide +kernel)
private lemma c768 : SC 236773283 237387713 := ck 65 7574 0x3306a3ad15052e38fa625e1604d8a632aabb2aada209975133d434683c912ecebf614fa74195dbc4bc60b846b733075194d8be5e7e9e1121f1eeec85f (by decide +kernel)
private lemma c769 : SC 237387713 238003201 := ck 56 7600 0x11971aa00595e04c7f27438bd6fbaa28af04f8c9926c57ad472bc03c21ad98958767ce4d6421dec0475cff9b598117d0a97a1c973f6d653463a32 (by decide +kernel)
private lemma c770 : SC 238003201 238619417 := ck 35 7654 0x3c44c2fa4cc90d3e3a7f2314da22840037d7a11c800f39ec83111d35c75a2fc49da113a98dc220e7d2219be56dac4064fefc2c8 (by decide +kernel)
private lemma c771 : SC 238619417 239236469 := ck 32 7670 0xd67142e9a9ffa9feeaf556b5ee6edee279eb6a56ede97ebef7a3b97c665a9ee859ea5ad5f59749aea6f4aa4acf562f6c6411 (by decide +kernel)
private lemma c772 : SC 239236469 239854169 := ck 37 7670 0x15e2507ae4ef76b2ea41ce38c169d3a6970e422ecb1373a86b89657a7f601dc90f39f683f1b9b7122983cb0c1742d29a159adfd16 (by decide +kernel)
private lemma c773 : SC 239854169 240472537 := ck 38 7678 0xb08fb4d407bb8a6a852eea5319056cfaff49d4153d3f07931b995df5f7694b78607fa06f6d73dac3800db5c1a002c552a3309b2e4 (by decide +kernel)
private lemma c774 : SC 240472537 241091621 := ck 36 7690 0x2ecf4bc7769bc1f2514702d3fb28a2f7fe815b018e6b2de2ccaf4409878af8ded83fdabf3299ebfddd242fc9f81ffb58007309b6 (by decide +kernel)
private lemma c775 : SC 241091621 241712027 := ck 40 7694 0x2ad7a93270d6c1c766e069e91b99dc70d880ff31ec698f3db92f2cb1dd31056c975a379a3a5afefe678a229ac6593360f1bf1a5741d (by decide +kernel)
private lemma c776 : SC 241712027 242333219 := ck 41 7702 0x164eea7e289925dc3856424ba6da407e93e78c8ec2c6be5b8ba1401d04241b02f4869292c59b77502a7b9e3f1e34f30a65e3a47d607c (by decide +kernel)
private lemma c777 : SC 242333219 242954791 := ck 46 7698 0x2f88090a6b0ac725532375a044737f8a85664ae7eefe7225a6c27b79a9a70b848f18b3eb09ee483d36094a43aa3d942897a9a3ec9648c0a (by decide +kernel)
private lemma c778 : SC 242954791 243577333 := ck 37 7730 0x18143d78725e6c14d194354ae815e7c609ffbc02c99a1014795896a4ad7506e5336e3d5667e3d9de05bfce3c739a795a8b690faab (by decide +kernel)
private lemma c779 : SC 243577333 244200353 := ck 50 7714 0x91aae9827308f20854a8c44838d4444b0d8ee2e8b92143fffb95f7246a641a3148b331b5ee45bee8f26df78a82cf721541fab797c3116b2ea (by decide +kernel)
private lemma c780 : SC 244200353 244824439 := ck 35 7754 0x3dd5968869db3e4e0440d64300cb7139f76ad43e5bb810e68ab095d1babff99c0534a972034837072e90e88582cf1adb7fcaabf (by decide +kernel)
private lemma c781 : SC 244824439 245449249 := ck 31 7770 0xe10be0738d7fad830f51af247e7a6c6edcfc858040545cff44c2596ba073a73eb69922c7db227fd87a9a8048e3c032cd0bf (by decide +kernel)
private lemma c782 : SC 245449249 246075149 := ck 32 7780 0xe3ffdac7cdfeaca66ad6ccb9de575ecf7d9d72d38261cd6e798479c9da7bb827025d97b5614cbef9ce5e5deb77c6b76be6cf (by decide +kernel)
private lemma c783 : SC 246075149 246701669 := ck 35 7784 0x45081bc64051e0e4588fe45e3346652d302b7ce7deba0a410148bb1dee36707df9ff180352e727c2d0eeb21cd09ed24545db312 (by decide +kernel)
private lemma c784 : SC 246701669 247329041 := ck 34 7794 0x2f4be431aabdef93aa5bdac59e3d3b3a02e673655783de74eabdbea43799fd8bc786cb668487a8f635d9ff5db2fd799ce4582 (by decide +kernel)
private lemma c785 : SC 247329041 247957357 := ck 34 7806 0x5d42a410e6908004c59d9fe840490fd66c89f4a429f5b3ba328ca1015c9ef3b4c837667ef4c37fdae2736570c7a3a6d835c40c (by decide +kernel)
private lemma c786 : SC 247957357 248586269 := ck 36 7810 0x2abced5fe2fd043a5f8642629fa55754269fc3f625e585762ad1cd4c02e902cd3123a623b5732c96b9720c426524b862ad348769 (by decide +kernel)
private lemma c787 : SC 248586269 249216001 := ck 34 7826 0x7ed735df3885a4926539daf42a0f8471495c79d82763c7dda3617ec79d6bee3fbc0071181884d0645cbb04db6e85fce393851f (by decide +kernel)
private lemma c788 : SC 249216001 249846431 := ck 29 7846 0x178a91fb9e7722ccd58177a15a893197cac01b8fb58e2be70b83b8118e0f552181f95b7940a3b100a9c3bd00cf4291de7b (by decide +kernel)
private lemma c789 : SC 249846431 250477849 := ck 42 7830 0xa3054fe996feaf3f3947c8f0a5697dfd489a10ecadf25ee265f434fe10223c706aed656916d585dd055d3c974de94c6000efde0e6a60 (by decide +kernel)
private lemma c790 : SC 250477849 251110007 := ck 56 7812 0xe6f93c483b132319e7cc3f2b60f3b404f4ea37e51902f7e6f3e6a54b241401f3b4b46954111e259a91ff84205ae46091efd4bfb2e2315e9d63f2 (by decide +kernel)
private lemma c791 : SC 251110007 251743069 := ck 36 7862 0x3035d6475fb2df2340410b09cf8882117e6775ec3c9f7670f3c08bf90f7de7f7b1053145b377953b900f1fca41d9ff0297eb0e06 (by decide +kernel)
private lemma c792 : SC 251743069 252376759 := ck 39 7866 0x6ecb834791b86bc26fc6a5f9088ebfd69d709f2a7035cc4ca3c4c2fb12946cd8cb1f2b9e87fadf7e73397e4edd2d4a8991e4b985b5 (by decide +kernel)
private lemma c793 : SC 252376759 253011383 := ck 32 7888 0xde673d67ecfe75fe7d3fe678dfae5194db6e2fd6e83b9c779ccd95bd327ca3f30e7776ce95ccef50ceed7dad85de89bd66db (by decide +kernel)
private lemma c794 : SC 253011383 253646671 := ck 40 7884 0x32a23d98348f683757cb8278dabaf2f47c847fa43beda062e02d47f347940a2193dc815602dc6fb9dd4b9688cd151edeb71da3b2387 (by decide +kernel)
private lemma c795 : SC 253646671 254282929 := ck 60 7854 0x16a6913fc54ce9410f2d72be49fb599135f26f26271c0198920f3f0be87908f0be7068a0ddf3730ee64d7e632971f4725cfb080fed556708f1bce11 (by decide +kernel)
private lemma c796 : SC 254282929 254919661 := ck 48 7886 0x6e3b6e84388d3a3d0cb4bc1fe7743cd64ca7245ea912e51df47dbd8b0d49478e6bafa813ea32ba4402ff67493fd35ebf55d7c9a936af4f6f (by decide +kernel)
private lemma c797 : SC 254919661 255557233 := ck 39 7914 0x5d4d4a3c042299fb7138f0aca1a21ffd7fbb2477773df1a35669ed2f23185d48d3521a00007110a9c222ddc5355db97c7609b165c2 (by decide +kernel)
private lemma c798 : SC 255557233 256195837 := ck 32 7938 0xf7b9576f32ee6ffac73a9dfdc079f25cf15d62def63debe763ef220b5636acb5cc765c4eb1cc4b5babebcd62776ead5a6360 (by decide +kernel)
private lemma c799 : SC 256195837 256835429 := ck 43 7926 0x42c14c903160897ebe85a515361c206f7ab4ce5dd495e7c803bf227b7cf4a2a21161ee04e43dd21aa0207ba629eb4546388e4497f95ee (by decide +kernel)
private lemma c800 : SC 256835429 257475509 := ck 52 7920 0xe15997b2b2ce3e361af010cb437ab6dde45f98548864b3e44e73368a7a5dbb7e0aa45654c248de0f87372c55fc9744e0d6f09cab16d595e722 (by decide +kernel)
private lemma c801 : SC 257475509 258116459 := ck 39 7956 0x71c8c1fe53ff5b558e336f99333ef35924aad7e7e86ba2c3787f502d1d87cb99e8198b58e60504b180e496a6edb5bb3afc67b2d9b5 (by decide +kernel)
private lemma c802 : SC 258116459 258758033 := ck 45 7952 0x9476129a9506ace4f5825b35a687caeaa43467b10eb6124b552f0a8ac908f911d3c738af5c97a430dc595521f5041d8864cf12ec31d04f (by decide +kernel)
private lemma c803 : SC 258758033 259400291 := ck 47 7958 0x1328cbd6a45ae50abe8c9a3e0ab2c68c8c26ae2982d69c6b32d1acea4a2892cd90c32c636b5cb932b818acedecea94f8ae392768781a47cb (by decide +kernel)
private lemma c804 : SC 259400291 260043737 := ck 32 7998 0xeb7bf96942fe2f3f6b7cf7bdbf753504ef257b66f337b75b535ef94c135c8e7b0d4f4fc731ae62fcd6f34cdf79d59fba4ebb (by decide +kernel)
private lemma c805 : SC 260043737 260687563 := ck 54 7964 0x11c098f08106be67b12551471080f2818b2a97f118ee9e0a29fb9da819600c620c3f4b2a9421772a370cade6884f557617feda53f7b311d82a9c (by decide +kernel)
private lemma c806 : SC 260687563 261332377 := ck 49 7986 0x1b390eb8d33f415d5773183f3876e6254b011bd23b0480375adbad9da0e166dff1b794c594226c15ec94b52f68096ff6ac90a8b6b7af68087 (by decide +kernel)
private lemma c807 : SC 261332377 261978049 := ck 57 7978 0x2ed4e459d580332b179fa538d8eff4ebcc5497fa1e0ca9154f5926f1d6ed1707987af78e8a1dc0996083ed3ab79d6b9ae90eb9aff16697683dbd4 (by decide +kernel)
private lemma c808 : SC 261978049 262624339 := ck 55 7992 0x50da8b730941beca0ba2c84e764d7b9f1fa12ab903540add4581d330905938747961d5e851b79b52cf037ea21786e95ab8920ecf68242be2d5a9 (by decide +kernel)
private lemma c809 : SC 262624339 263271563 := ck 55 8004 0x5470006af37e988f19bb85a92c4802b805a32375249292e9fd7d626ba22f27cdc844820b571ec8df951c4a7a8c7216c39f555012c4ddc85aecda (by decide +kernel)
private lemma c810 : SC 263271563 263919413 := ck 43 8036 0x34282dc9391aec67cab1e6ab46292ebe877c3586b2153c1605a9ea2e5d7a20d6040f376991568a9d527520cc21a20f0fc8e7f3085b073 (by decide +kernel)
private lemma c811 : SC 263919413 264568309 := ck 52 8028 0xfbd320a89ba18d374af13f06fade77d12101e156fff5daf7eadd25767f1e03a838b4b345abde3d9cd8a034297123cc99ec23a330f4f100f2bc (by decide +kernel)
private lemma c812 : SC 264568309 265218209 := ck 36 8072 0x3008f17f99ebe9c8b3bb6f6a684c11cd1d7079a658b67254b06fbbed84422e886fc152b529f19c501773e82be4a6d173f5519d54 (by decide +kernel)
private lemma c813 : SC 265218209 265868621 := ck 41 8070 0x15b53f6a7401638c904838a64471859264af5afa87b69edb2d061a97638893704e7ec004d22e8c3b330ba968211de9ceef2fe096721e (by decide +kernel)
private lemma c814 : SC 265868621 266519753 := ck 41 8080 0x12a24999876e97c10508a8beaa03b57b8d8a0240638ed540d12492095f006e2a2473920c05e0ba1fd0f9840ff9b9037c73152d387086 (by decide +kernel)
private lemma c815 : SC 266519753 267171953 := ck 32 8110 0xffb2ad569cae78bb133ee673af779cc53985ef99e8333b227cc7299dc2fb8ef24ceaae9d6eaad08aae9f354eef763594cf34 (by decide +kernel)
private lemma c816 : SC 267171953 267824827 := ck 38 8106 0x8955ccef36887925ddc4a1d5e7d752ea11e72f36460006ef5cdb582c540111ac325c32ddefd834f3df1135da5efae806dd1c40ae6 (by decide +kernel)
private lemma c817 : SC 267824827 268437431 := close_chunk 41 8110 75 0x2f18e27aea47a3187f9c836e9794e85aaabe5f946204458eb34f35407bcc7094629a158e70b4bf4b8c21e3e5671c56b6539e1 (by decide +kernel)

-- =============================================================================
-- SECTION 4: BALANCED MERGE TREE AND STANDALONE QUADRATIC STRIP THEOREMS
-- =============================================================================

private lemma close_full_band : SC 26243 268437431 :=
  mrg (m8 (m8 (m8 c1 c2 c3 c4 c5 c6 c7 c8) (m8 c9 c10 c11 c12 c13 c14 c15 c16) (m8 c17 c18 c19 c20
    c21 c22 c23 c24) (m8 c25 c26 c27 c28 c29 c30 c31 c32) (m8 c33 c34 c35 c36 c37 c38 c39 c40) (m8
    c41 c42 c43 c44 c45 c46 c47 c48) (m8 c49 c50 c51 c52 c53 c54 c55 c56) (m8 c57 c58 c59 c60 c61
    c62 c63 c64)) (m8 (m8 c65 c66 c67 c68 c69 c70 c71 c72) (m8 c73 c74 c75 c76 c77 c78 c79 c80) (m8
    c81 c82 c83 c84 c85 c86 c87 c88) (m8 c89 c90 c91 c92 c93 c94 c95 c96) (m8 c97 c98 c99 c100 c101
    c102 c103 c104) (m8 c105 c106 c107 c108 c109 c110 c111 c112) (m8 c113 c114 c115 c116 c117 c118
    c119 c120) (m8 c121 c122 c123 c124 c125 c126 c127 c128)) (m8 (m8 c129 c130 c131 c132 c133 c134
    c135 c136) (m8 c137 c138 c139 c140 c141 c142 c143 c144) (m8 c145 c146 c147 c148 c149 c150 c151
    c152) (m8 c153 c154 c155 c156 c157 c158 c159 c160) (m8 c161 c162 c163 c164 c165 c166 c167 c168)
    (m8 c169 c170 c171 c172 c173 c174 c175 c176) (m8 c177 c178 c179 c180 c181 c182 c183 c184) (m8
    c185 c186 c187 c188 c189 c190 c191 c192)) (m8 (m8 c193 c194 c195 c196 c197 c198 c199 c200) (m8
    c201 c202 c203 c204 c205 c206 c207 c208) (m8 c209 c210 c211 c212 c213 c214 c215 c216) (m8 c217
    c218 c219 c220 c221 c222 c223 c224) (m8 c225 c226 c227 c228 c229 c230 c231 c232) (m8 c233 c234
    c235 c236 c237 c238 c239 c240) (m8 c241 c242 c243 c244 c245 c246 c247 c248) (m8 c249 c250 c251
    c252 c253 c254 c255 c256)) (m8 (m8 c257 c258 c259 c260 c261 c262 c263 c264) (m8 c265 c266 c267
    c268 c269 c270 c271 c272) (m8 c273 c274 c275 c276 c277 c278 c279 c280) (m8 c281 c282 c283 c284
    c285 c286 c287 c288) (m8 c289 c290 c291 c292 c293 c294 c295 c296) (m8 c297 c298 c299 c300 c301
    c302 c303 c304) (m8 c305 c306 c307 c308 c309 c310 c311 c312) (m8 c313 c314 c315 c316 c317 c318
    c319 c320)) (m8 (m8 c321 c322 c323 c324 c325 c326 c327 c328) (m8 c329 c330 c331 c332 c333 c334
    c335 c336) (m8 c337 c338 c339 c340 c341 c342 c343 c344) (m8 c345 c346 c347 c348 c349 c350 c351
    c352) (m8 c353 c354 c355 c356 c357 c358 c359 c360) (m8 c361 c362 c363 c364 c365 c366 c367 c368)
    (m8 c369 c370 c371 c372 c373 c374 c375 c376) (m8 c377 c378 c379 c380 c381 c382 c383 c384)) (m8
    (m8 c385 c386 c387 c388 c389 c390 c391 c392) (m8 c393 c394 c395 c396 c397 c398 c399 c400) (m8
    c401 c402 c403 c404 c405 c406 c407 c408) (m8 c409 c410 c411 c412 c413 c414 c415 c416) (m8 c417
    c418 c419 c420 c421 c422 c423 c424) (m8 c425 c426 c427 c428 c429 c430 c431 c432) (m8 c433 c434
    c435 c436 c437 c438 c439 c440) (m8 c441 c442 c443 c444 c445 c446 c447 c448)) (m8 (m8 c449 c450
    c451 c452 c453 c454 c455 c456) (m8 c457 c458 c459 c460 c461 c462 c463 c464) (m8 c465 c466 c467
    c468 c469 c470 c471 c472) (m8 c473 c474 c475 c476 c477 c478 c479 c480) (m8 c481 c482 c483 c484
    c485 c486 c487 c488) (m8 c489 c490 c491 c492 c493 c494 c495 c496) (m8 c497 c498 c499 c500 c501
    c502 c503 c504) (m8 c505 c506 c507 c508 c509 c510 c511 c512))) (m8 (m8 (m8 c513 c514 c515 c516
    c517 c518 c519 c520) (m8 c521 c522 c523 c524 c525 c526 c527 c528) (m8 c529 c530 c531 c532 c533
    c534 c535 c536) (m8 c537 c538 c539 c540 c541 c542 c543 c544) (m8 c545 c546 c547 c548 c549 c550
    c551 c552) (m8 c553 c554 c555 c556 c557 c558 c559 c560) (m8 c561 c562 c563 c564 c565 c566 c567
    c568) (m8 c569 c570 c571 c572 c573 c574 c575 c576)) (m8 (m8 c577 c578 c579 c580 c581 c582 c583
    c584) (m8 c585 c586 c587 c588 c589 c590 c591 c592) (m8 c593 c594 c595 c596 c597 c598 c599 c600)
    (m8 c601 c602 c603 c604 c605 c606 c607 c608) (m8 c609 c610 c611 c612 c613 c614 c615 c616) (m8
    c617 c618 c619 c620 c621 c622 c623 c624) (m8 c625 c626 c627 c628 c629 c630 c631 c632) (m8 c633
    c634 c635 c636 c637 c638 c639 c640)) (m8 (m8 c641 c642 c643 c644 c645 c646 c647 c648) (m8 c649
    c650 c651 c652 c653 c654 c655 c656) (m8 c657 c658 c659 c660 c661 c662 c663 c664) (m8 c665 c666
    c667 c668 c669 c670 c671 c672) (m8 c673 c674 c675 c676 c677 c678 c679 c680) (m8 c681 c682 c683
    c684 c685 c686 c687 c688) (m8 c689 c690 c691 c692 c693 c694 c695 c696) (m8 c697 c698 c699 c700
    c701 c702 c703 c704)) (m8 (m8 c705 c706 c707 c708 c709 c710 c711 c712) (m8 c713 c714 c715 c716
    c717 c718 c719 c720) (m8 c721 c722 c723 c724 c725 c726 c727 c728) (m8 c729 c730 c731 c732 c733
    c734 c735 c736) (m8 c737 c738 c739 c740 c741 c742 c743 c744) (m8 c745 c746 c747 c748 c749 c750
    c751 c752) (m8 c753 c754 c755 c756 c757 c758 c759 c760) (m8 c761 c762 c763 c764 c765 c766 c767
    c768)) (mrg (m8 c769 c770 c771 c772 c773 c774 c775 c776) (m8 c777 c778 c779 c780 c781 c782 c783
    c784)) (mrg (m8 c785 c786 c787 c788 c789 c790 c791 c792) (m8 c793 c794 c795 c796 c797 c798 c799
    c800)) (mrg (m8 c801 c802 c803 c804 c805 c806 c807 c808) (m8 c809 c810 c811 c812 c813 c814 c815
    c816)) c817)

/-- Pure-kernel prime-witness extension closing the entire `[67108864, 268435456]` (`[2^26, 2^28]`)
    band in the quadratic strip `m ≤ 4 * k ^ 2`. -/
private theorem erdos677_close_quadratic_strip_67108864_to_268435456 {k m n : ℕ}
    (hnm : n + k ≤ m) (hlo : 67108864 ≤ m) (hstrip : m ≤ min (4 * k ^ 2) 268435456) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k := by
  have hm4k2 : m ≤ 4 * k ^ 2 := le_trans hstrip (min_le_left _ _)
  have hm_hi : m ≤ 268435456 := le_trans hstrip (min_le_right _ _)
  exact close_full_band (by omega) (by omega) hm4k2 hnm

/-- Complete standalone pure-kernel closure of the entire quadratic strip
    `324 * k ≤ m ≤ min (4 * k ^ 2) 268435456` (`2 ^ 28`) for all `29 ≤ k`. -/
private theorem erdos677_close_quadratic_strip_up_to_268435456 {k m n : ℕ}
    (hk29 : 29 ≤ k) (hnm : n + k ≤ m) (hm324 : 324 * k ≤ m)
    (hstrip : m ≤ min (4 * k ^ 2) 268435456) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k := by
  have hm4k2 : m ≤ 4 * k ^ 2 := le_trans hstrip (min_le_left _ _)
  have hm_hi : m ≤ 268435456 := le_trans hstrip (min_le_right _ _)
  have hk81 : 81 ≤ k := by
    have h1 : 324 * k ≤ 4 * k ^ 2 := le_trans hm324 hm4k2
    nlinarith
  exact close_full_band (by omega) (by omega) hm4k2 hnm

/-- Direct corollary: closes the ENTIRE quadratic strip `324 * k ≤ m ≤ 4 * k ^ 2`
    for ALL `81 ≤ k ≤ 8192`. -/
private theorem erdos677_close_full_quadratic_strip_k_le_8192 {k m n : ℕ}
    (hk_lo : 81 ≤ k) (hk_hi : k ≤ 8192) (hnm : n + k ≤ m)
    (hm324 : 324 * k ≤ m) (hm4k2 : m ≤ 4 * k ^ 2) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k := by
  have hm_cap : m ≤ 268435456 := by nlinarith
  exact erdos677_close_quadratic_strip_up_to_268435456 (by omega) hnm hm324 (le_min hm4k2 hm_cap)

end Erdos677HighMFiniteBand2pow26To2pow28

theorem OMA.solution : OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H4_R2_H1_R1.H1 := by
  intro k m n hk hmn h324 hstrip
  exact Erdos677HighMFiniteBand2pow26To2pow28.erdos677_close_quadratic_strip_up_to_268435456
    hk hmn h324 hstrip
