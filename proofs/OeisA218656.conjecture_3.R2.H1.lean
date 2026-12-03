import OMAReductions.R_OeisA218656_conjecture_3_R2
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.NormNum.Prime

namespace OMA.A218656P

/-- binary modular exponentiation with fuel -/
def pm (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % m
  | fuel + 1, b, e =>
    if e = 0 then 1 % m
    else if e % 2 = 1 then b * pm m fuel (b * b % m) (e / 2) % m
    else pm m fuel (b * b % m) (e / 2)

theorem pm_spec (m : ℕ) : ∀ (fuel b e : ℕ), e < 2 ^ fuel →
    ((pm m fuel b e : ℕ) : ZMod m) = (b : ZMod m) ^ e := by
  intro fuel
  induction fuel with
  | zero =>
    intro b e he
    have : e = 0 := by simpa using he
    subst this
    simp [pm]
  | succ k ih =>
    intro b e he
    have hk : e / 2 < 2 ^ k := by
      rw [pow_succ] at he
      omega
    have hrec := ih (b * b % m) (e / 2) hk
    simp only [Nat.cast_mul, ZMod.natCast_mod] at hrec
    by_cases h0 : e = 0
    · subst h0
      simp [pm]
    · by_cases h1 : e % 2 = 1
      · simp only [pm, h0, h1, if_false, if_true, ZMod.natCast_mod, Nat.cast_mul, hrec]
        rw [← pow_two, ← pow_mul, ← pow_succ']
        congr 1
        omega
      · simp only [pm, h0, h1, if_false, hrec]
        rw [← pow_two, ← pow_mul]
        congr 1
        omega

/-- every prime dividing a product of prime powers is one of the bases -/
theorem mem_of_dvd_prod (q : ℕ) (hq : q.Prime) : ∀ (fs : List (ℕ × ℕ)),
    (∀ f ∈ fs, f.1.Prime) → q ∣ (fs.map (fun f => f.1 ^ f.2)).prod → ∃ f ∈ fs, f.1 = q := by
  intro fs
  induction fs with
  | nil =>
    intro _ h
    simp only [List.map_nil, List.prod_nil, Nat.dvd_one] at h
    exact absurd h hq.one_lt.ne'
  | cons f fs ih =>
    intro hall h
    simp only [List.map_cons, List.prod_cons] at h
    rcases (Nat.Prime.dvd_mul hq).1 h with h1 | h1
    · have h2 := hq.dvd_of_dvd_pow h1
      have hf : f.1.Prime := hall f (by simp)
      exact ⟨f, by simp, ((Nat.prime_dvd_prime_iff_eq hq hf).1 h2).symm⟩
    · obtain ⟨g, hg, hgq⟩ := ih (fun g hg => hall g (by simp [hg])) h1
      exact ⟨g, by simp [hg], hgq⟩

theorem pm_lt (m : ℕ) (hm : 0 < m) : ∀ fuel b e, pm m fuel b e < m
  | 0, _, _ => Nat.mod_lt _ hm
  | k + 1, b, e => by
    unfold pm
    split_ifs
    · exact Nat.mod_lt _ hm
    · exact Nat.mod_lt _ hm
    · exact pm_lt m hm k _ _

theorem pratt (p g : ℕ) (fs : List (ℕ × ℕ)) (hp : 2 ≤ p)
    (hprod : p - 1 = (fs.map (fun f => f.1 ^ f.2)).prod)
    (hfs : ∀ f ∈ fs, f.1.Prime)
    (hsize : p < 2 ^ 64)
    (h1 : pm p 64 g (p - 1) = 1)
    (h2 : ∀ f ∈ fs, pm p 64 g ((p - 1) / f.1) ≠ 1) : p.Prime := by
  apply lucas_primality p (g : ZMod p)
  · rw [← pm_spec p 64 g (p - 1) (by omega), h1, Nat.cast_one]
  · intro q hq hdvd
    rw [hprod] at hdvd
    obtain ⟨f, hf, hfq⟩ := mem_of_dvd_prod q hq fs hfs hdvd
    have hne := h2 f hf
    rw [hfq] at hne
    rw [← pm_spec p 64 g ((p - 1) / q) (by
      have : (p - 1) / q ≤ p - 1 := Nat.div_le_self _ _
      omega)]
    intro heq
    apply hne
    have hlt : pm p 64 g ((p - 1) / q) < p := pm_lt p (by omega) _ _ _
    have heq' : ((pm p 64 g ((p - 1) / q) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      rw [Nat.cast_one]; exact heq
    rw [ZMod.natCast_eq_natCast_iff'] at heq'
    rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega)] at heq'
    exact heq'

theorem P65537 : Nat.Prime 65537 :=
  pratt 65537 3 [(2, 16)] (by norm_num) (by norm_num)
    (fun f hf => by simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf; subst hf; exact Nat.prime_two)
    (by norm_num) (by decide) (by decide)

theorem P68351 : Nat.Prime 68351 :=
  pratt 68351 17 [(2, 1), (5, 2), (1367, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 5), (by norm_num : Nat.Prime 1367)])
    (by norm_num) (by decide) (by decide)

theorem P73823 : Nat.Prime 73823 :=
  pratt 73823 5 [(2, 1), (7, 1), (5273, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 7), (by norm_num : Nat.Prime 5273)])
    (by norm_num) (by decide) (by decide)

theorem P76829 : Nat.Prime 76829 :=
  pratt 76829 2 [(2, 2), (19207, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 19207)])
    (by norm_num) (by decide) (by decide)

theorem P78593 : Nat.Prime 78593 :=
  pratt 78593 3 [(2, 8), (307, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 307)])
    (by norm_num) (by decide) (by decide)

theorem P84809 : Nat.Prime 84809 :=
  pratt 84809 3 [(2, 3), (10601, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 10601)])
    (by norm_num) (by decide) (by decide)

theorem P91691 : Nat.Prime 91691 :=
  pratt 91691 2 [(2, 1), (5, 1), (53, 1), (173, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 5), (by norm_num : Nat.Prime 53), (by norm_num : Nat.Prime 173)])
    (by norm_num) (by decide) (by decide)

theorem P93607 : Nat.Prime 93607 :=
  pratt 93607 3 [(2, 1), (3, 1), (15601, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 3), (by norm_num : Nat.Prime 15601)])
    (by norm_num) (by decide) (by decide)

theorem P95131 : Nat.Prime 95131 :=
  pratt 95131 7 [(2, 1), (3, 2), (5, 1), (7, 1), (151, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 3), (by norm_num : Nat.Prime 5), (by norm_num : Nat.Prime 7), (by norm_num : Nat.Prime 151)])
    (by norm_num) (by decide) (by decide)

theorem P96199 : Nat.Prime 96199 :=
  pratt 96199 3 [(2, 1), (3, 1), (16033, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 3), (by norm_num : Nat.Prime 16033)])
    (by norm_num) (by decide) (by decide)

theorem P103681 : Nat.Prime 103681 :=
  pratt 103681 11 [(2, 8), (3, 4), (5, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 3), (by norm_num : Nat.Prime 5)])
    (by norm_num) (by decide) (by decide)

theorem P106303 : Nat.Prime 106303 :=
  pratt 106303 3 [(2, 1), (3, 1), (7, 1), (2531, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 3), (by norm_num : Nat.Prime 7), (by norm_num : Nat.Prime 2531)])
    (by norm_num) (by decide) (by decide)

theorem P106957 : Nat.Prime 106957 :=
  pratt 106957 5 [(2, 2), (3, 2), (2971, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 3), (by norm_num : Nat.Prime 2971)])
    (by norm_num) (by decide) (by decide)

theorem P109897 : Nat.Prime 109897 :=
  pratt 109897 10 [(2, 3), (3, 1), (19, 1), (241, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 3), (by norm_num : Nat.Prime 19), (by norm_num : Nat.Prime 241)])
    (by norm_num) (by decide) (by decide)

theorem P111317 : Nat.Prime 111317 :=
  pratt 111317 2 [(2, 2), (17, 1), (1637, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 17), (by norm_num : Nat.Prime 1637)])
    (by norm_num) (by decide) (by decide)

theorem P114043 : Nat.Prime 114043 :=
  pratt 114043 2 [(2, 1), (3, 1), (83, 1), (229, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 3), (by norm_num : Nat.Prime 83), (by norm_num : Nat.Prime 229)])
    (by norm_num) (by decide) (by decide)

theorem P126631 : Nat.Prime 126631 :=
  pratt 126631 6 [(2, 1), (3, 3), (5, 1), (7, 1), (67, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 3), (by norm_num : Nat.Prime 5), (by norm_num : Nat.Prime 7), (by norm_num : Nat.Prime 67)])
    (by norm_num) (by decide) (by decide)

theorem P128473 : Nat.Prime 128473 :=
  pratt 128473 5 [(2, 3), (3, 1), (53, 1), (101, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 3), (by norm_num : Nat.Prime 53), (by norm_num : Nat.Prime 101)])
    (by norm_num) (by decide) (by decide)

theorem P130973 : Nat.Prime 130973 :=
  pratt 130973 2 [(2, 2), (137, 1), (239, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 137), (by norm_num : Nat.Prime 239)])
    (by norm_num) (by decide) (by decide)

theorem P140191 : Nat.Prime 140191 :=
  pratt 140191 3 [(2, 1), (3, 1), (5, 1), (4673, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 3), (by norm_num : Nat.Prime 5), (by norm_num : Nat.Prime 4673)])
    (by norm_num) (by decide) (by decide)

theorem P159553 : Nat.Prime 159553 :=
  pratt 159553 5 [(2, 6), (3, 2), (277, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 3), (by norm_num : Nat.Prime 277)])
    (by norm_num) (by decide) (by decide)

theorem P164513 : Nat.Prime 164513 :=
  pratt 164513 3 [(2, 5), (53, 1), (97, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 53), (by norm_num : Nat.Prime 97)])
    (by norm_num) (by decide) (by decide)

theorem P168533 : Nat.Prime 168533 :=
  pratt 168533 3 [(2, 2), (7, 1), (13, 1), (463, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 7), (by norm_num : Nat.Prime 13), (by norm_num : Nat.Prime 463)])
    (by norm_num) (by decide) (by decide)

theorem P170293 : Nat.Prime 170293 :=
  pratt 170293 2 [(2, 2), (3, 1), (23, 1), (617, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 3), (by norm_num : Nat.Prime 23), (by norm_num : Nat.Prime 617)])
    (by norm_num) (by decide) (by decide)

theorem P181439 : Nat.Prime 181439 :=
  pratt 181439 11 [(2, 1), (83, 1), (1093, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 83), (by norm_num : Nat.Prime 1093)])
    (by norm_num) (by decide) (by decide)

theorem P181903 : Nat.Prime 181903 :=
  pratt 181903 3 [(2, 1), (3, 1), (7, 1), (61, 1), (71, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 3), (by norm_num : Nat.Prime 7), (by norm_num : Nat.Prime 61), (by norm_num : Nat.Prime 71)])
    (by norm_num) (by decide) (by decide)

theorem P183119 : Nat.Prime 183119 :=
  pratt 183119 17 [(2, 1), (13, 1), (7043, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 13), (by norm_num : Nat.Prime 7043)])
    (by norm_num) (by decide) (by decide)

theorem P183383 : Nat.Prime 183383 :=
  pratt 183383 5 [(2, 1), (91691, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl
      exacts [Nat.prime_two, P91691])
    (by norm_num) (by decide) (by decide)

theorem P237233 : Nat.Prime 237233 :=
  pratt 237233 3 [(2, 4), (14827, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 14827)])
    (by norm_num) (by decide) (by decide)

theorem P242729 : Nat.Prime 242729 :=
  pratt 242729 3 [(2, 3), (30341, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 30341)])
    (by norm_num) (by decide) (by decide)

theorem P242773 : Nat.Prime 242773 :=
  pratt 242773 2 [(2, 2), (3, 1), (20231, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 3), (by norm_num : Nat.Prime 20231)])
    (by norm_num) (by decide) (by decide)

theorem P248887 : Nat.Prime 248887 :=
  pratt 248887 3 [(2, 1), (3, 3), (11, 1), (419, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 3), (by norm_num : Nat.Prime 11), (by norm_num : Nat.Prime 419)])
    (by norm_num) (by decide) (by decide)

theorem P255641 : Nat.Prime 255641 :=
  pratt 255641 6 [(2, 3), (5, 1), (7, 1), (11, 1), (83, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 5), (by norm_num : Nat.Prime 7), (by norm_num : Nat.Prime 11), (by norm_num : Nat.Prime 83)])
    (by norm_num) (by decide) (by decide)

theorem P322433 : Nat.Prime 322433 :=
  pratt 322433 7 [(2, 7), (11, 1), (229, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 11), (by norm_num : Nat.Prime 229)])
    (by norm_num) (by decide) (by decide)

theorem P323651 : Nat.Prime 323651 :=
  pratt 323651 10 [(2, 1), (5, 2), (6473, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 5), (by norm_num : Nat.Prime 6473)])
    (by norm_num) (by decide) (by decide)

theorem P366239 : Nat.Prime 366239 :=
  pratt 366239 11 [(2, 1), (183119, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl
      exacts [Nat.prime_two, P183119])
    (by norm_num) (by decide) (by decide)

theorem P390353 : Nat.Prime 390353 :=
  pratt 390353 3 [(2, 4), (31, 1), (787, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 31), (by norm_num : Nat.Prime 787)])
    (by norm_num) (by decide) (by decide)

theorem P396719 : Nat.Prime 396719 :=
  pratt 396719 11 [(2, 1), (7, 1), (43, 1), (659, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 7), (by norm_num : Nat.Prime 43), (by norm_num : Nat.Prime 659)])
    (by norm_num) (by decide) (by decide)

theorem P419701 : Nat.Prime 419701 :=
  pratt 419701 6 [(2, 2), (3, 1), (5, 2), (1399, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 3), (by norm_num : Nat.Prime 5), (by norm_num : Nat.Prime 1399)])
    (by norm_num) (by decide) (by decide)

theorem P444833 : Nat.Prime 444833 :=
  pratt 444833 3 [(2, 5), (13901, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 13901)])
    (by norm_num) (by decide) (by decide)

theorem P588953 : Nat.Prime 588953 :=
  pratt 588953 3 [(2, 3), (7, 1), (13, 1), (809, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 7), (by norm_num : Nat.Prime 13), (by norm_num : Nat.Prime 809)])
    (by norm_num) (by decide) (by decide)

theorem P599993 : Nat.Prime 599993 :=
  pratt 599993 3 [(2, 3), (37, 1), (2027, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 37), (by norm_num : Nat.Prime 2027)])
    (by norm_num) (by decide) (by decide)

theorem P609307 : Nat.Prime 609307 :=
  pratt 609307 14 [(2, 1), (3, 1), (173, 1), (587, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 3), (by norm_num : Nat.Prime 173), (by norm_num : Nat.Prime 587)])
    (by norm_num) (by decide) (by decide)

theorem P644867 : Nat.Prime 644867 :=
  pratt 644867 2 [(2, 1), (322433, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl
      exacts [Nat.prime_two, P322433])
    (by norm_num) (by decide) (by decide)

theorem P647891 : Nat.Prime 647891 :=
  pratt 647891 6 [(2, 1), (5, 1), (67, 1), (967, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 5), (by norm_num : Nat.Prime 67), (by norm_num : Nat.Prime 967)])
    (by norm_num) (by decide) (by decide)

theorem P675481 : Nat.Prime 675481 :=
  pratt 675481 19 [(2, 3), (3, 1), (5, 1), (13, 1), (433, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 3), (by norm_num : Nat.Prime 5), (by norm_num : Nat.Prime 13), (by norm_num : Nat.Prime 433)])
    (by norm_num) (by decide) (by decide)

theorem P700897 : Nat.Prime 700897 :=
  pratt 700897 15 [(2, 5), (3, 1), (7, 2), (149, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 3), (by norm_num : Nat.Prime 7), (by norm_num : Nat.Prime 149)])
    (by norm_num) (by decide) (by decide)

theorem P704719 : Nat.Prime 704719 :=
  pratt 704719 37 [(2, 1), (3, 2), (7, 2), (17, 1), (47, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 3), (by norm_num : Nat.Prime 7), (by norm_num : Nat.Prime 17), (by norm_num : Nat.Prime 47)])
    (by norm_num) (by decide) (by decide)

theorem P767051 : Nat.Prime 767051 :=
  pratt 767051 2 [(2, 1), (5, 2), (23, 2), (29, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 5), (by norm_num : Nat.Prime 23), (by norm_num : Nat.Prime 29)])
    (by norm_num) (by decide) (by decide)

theorem P837931 : Nat.Prime 837931 :=
  pratt 837931 10 [(2, 1), (3, 1), (5, 1), (17, 1), (31, 1), (53, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 3), (by norm_num : Nat.Prime 5), (by norm_num : Nat.Prime 17), (by norm_num : Nat.Prime 31), (by norm_num : Nat.Prime 53)])
    (by norm_num) (by decide) (by decide)

theorem P937877 : Nat.Prime 937877 :=
  pratt 937877 2 [(2, 2), (37, 1), (6337, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 37), (by norm_num : Nat.Prime 6337)])
    (by norm_num) (by decide) (by decide)

theorem P971093 : Nat.Prime 971093 :=
  pratt 971093 2 [(2, 2), (242773, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl
      exacts [Nat.prime_two, P242773])
    (by norm_num) (by decide) (by decide)

theorem P1021759 : Nat.Prime 1021759 :=
  pratt 1021759 3 [(2, 1), (3, 1), (170293, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 3), P170293])
    (by norm_num) (by decide) (by decide)

theorem P1038119 : Nat.Prime 1038119 :=
  pratt 1038119 11 [(2, 1), (311, 1), (1669, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 311), (by norm_num : Nat.Prime 1669)])
    (by norm_num) (by decide) (by decide)

theorem P1069571 : Nat.Prime 1069571 :=
  pratt 1069571 2 [(2, 1), (5, 1), (106957, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 5), P106957])
    (by norm_num) (by decide) (by decide)

theorem P1193369 : Nat.Prime 1193369 :=
  pratt 1193369 3 [(2, 3), (11, 1), (71, 1), (191, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 11), (by norm_num : Nat.Prime 71), (by norm_num : Nat.Prime 191)])
    (by norm_num) (by decide) (by decide)

theorem P1237939 : Nat.Prime 1237939 :=
  pratt 1237939 10 [(2, 1), (3, 1), (13, 1), (59, 1), (269, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 3), (by norm_num : Nat.Prime 13), (by norm_num : Nat.Prime 59), (by norm_num : Nat.Prime 269)])
    (by norm_num) (by decide) (by decide)

theorem P1249681 : Nat.Prime 1249681 :=
  pratt 1249681 19 [(2, 4), (3, 1), (5, 1), (41, 1), (127, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 3), (by norm_num : Nat.Prime 5), (by norm_num : Nat.Prime 41), (by norm_num : Nat.Prime 127)])
    (by norm_num) (by decide) (by decide)

theorem P1295783 : Nat.Prime 1295783 :=
  pratt 1295783 5 [(2, 1), (647891, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl
      exacts [Nat.prime_two, P647891])
    (by norm_num) (by decide) (by decide)

theorem P1534103 : Nat.Prime 1534103 :=
  pratt 1534103 5 [(2, 1), (767051, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl
      exacts [Nat.prime_two, P767051])
    (by norm_num) (by decide) (by decide)

theorem P1729621 : Nat.Prime 1729621 :=
  pratt 1729621 2 [(2, 2), (3, 3), (5, 1), (3203, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 3), (by norm_num : Nat.Prime 5), (by norm_num : Nat.Prime 3203)])
    (by norm_num) (by decide) (by decide)

theorem P1929163 : Nat.Prime 1929163 :=
  pratt 1929163 2 [(2, 1), (3, 1), (47, 1), (6841, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 3), (by norm_num : Nat.Prime 47), (by norm_num : Nat.Prime 6841)])
    (by norm_num) (by decide) (by decide)

theorem P2026663 : Nat.Prime 2026663 :=
  pratt 2026663 3 [(2, 1), (3, 1), (11, 1), (30707, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 3), (by norm_num : Nat.Prime 11), (by norm_num : Nat.Prime 30707)])
    (by norm_num) (by decide) (by decide)

theorem P2070241 : Nat.Prime 2070241 :=
  pratt 2070241 22 [(2, 5), (3, 1), (5, 1), (19, 1), (227, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 3), (by norm_num : Nat.Prime 5), (by norm_num : Nat.Prime 19), (by norm_num : Nat.Prime 227)])
    (by norm_num) (by decide) (by decide)

theorem P2286511 : Nat.Prime 2286511 :=
  pratt 2286511 6 [(2, 1), (3, 1), (5, 1), (199, 1), (383, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 3), (by norm_num : Nat.Prime 5), (by norm_num : Nat.Prime 199), (by norm_num : Nat.Prime 383)])
    (by norm_num) (by decide) (by decide)

theorem P2556373 : Nat.Prime 2556373 :=
  pratt 2556373 14 [(2, 2), (3, 1), (7, 1), (13, 1), (2341, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 3), (by norm_num : Nat.Prime 7), (by norm_num : Nat.Prime 13), (by norm_num : Nat.Prime 2341)])
    (by norm_num) (by decide) (by decide)

theorem P2597339 : Nat.Prime 2597339 :=
  pratt 2597339 2 [(2, 1), (19, 1), (68351, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 19), P68351])
    (by norm_num) (by decide) (by decide)

theorem P2933869 : Nat.Prime 2933869 :=
  pratt 2933869 2 [(2, 2), (3, 1), (7, 1), (53, 1), (659, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 3), (by norm_num : Nat.Prime 7), (by norm_num : Nat.Prime 53), (by norm_num : Nat.Prime 659)])
    (by norm_num) (by decide) (by decide)

theorem P3654389 : Nat.Prime 3654389 :=
  pratt 3654389 2 [(2, 2), (17, 1), (61, 1), (881, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 17), (by norm_num : Nat.Prime 61), (by norm_num : Nat.Prime 881)])
    (by norm_num) (by decide) (by decide)

theorem P3947579 : Nat.Prime 3947579 :=
  pratt 3947579 2 [(2, 1), (103, 1), (19163, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 103), (by norm_num : Nat.Prime 19163)])
    (by norm_num) (by decide) (by decide)

theorem P4240451 : Nat.Prime 4240451 :=
  pratt 4240451 2 [(2, 1), (5, 2), (84809, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 5), P84809])
    (by norm_num) (by decide) (by decide)

theorem P4267891 : Nat.Prime 4267891 :=
  pratt 4267891 2 [(2, 1), (3, 4), (5, 1), (11, 1), (479, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 3), (by norm_num : Nat.Prime 5), (by norm_num : Nat.Prime 11), (by norm_num : Nat.Prime 479)])
    (by norm_num) (by decide) (by decide)

theorem P4558717 : Nat.Prime 4558717 :=
  pratt 4558717 2 [(2, 2), (3, 2), (126631, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 3), P126631])
    (by norm_num) (by decide) (by decide)

theorem P5036413 : Nat.Prime 5036413 :=
  pratt 5036413 2 [(2, 2), (3, 1), (419701, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 3), P419701])
    (by norm_num) (by decide) (by decide)

theorem P6844483 : Nat.Prime 6844483 :=
  pratt 6844483 2 [(2, 1), (3, 2), (37, 1), (43, 1), (239, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 3), (by norm_num : Nat.Prime 37), (by norm_num : Nat.Prime 43), (by norm_num : Nat.Prime 239)])
    (by norm_num) (by decide) (by decide)

theorem P7895159 : Nat.Prime 7895159 :=
  pratt 7895159 23 [(2, 1), (3947579, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl
      exacts [Nat.prime_two, P3947579])
    (by norm_num) (by decide) (by decide)

theorem P9933887 : Nat.Prime 9933887 :=
  pratt 9933887 5 [(2, 1), (433, 1), (11471, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 433), (by norm_num : Nat.Prime 11471)])
    (by norm_num) (by decide) (by decide)

theorem P10247623 : Nat.Prime 10247623 :=
  pratt 10247623 3 [(2, 1), (3, 1), (7, 1), (11, 1), (41, 1), (541, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 3), (by norm_num : Nat.Prime 7), (by norm_num : Nat.Prime 11), (by norm_num : Nat.Prime 41), (by norm_num : Nat.Prime 541)])
    (by norm_num) (by decide) (by decide)

theorem P10560629 : Nat.Prime 10560629 :=
  pratt 10560629 2 [(2, 2), (13, 1), (43, 1), (4723, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 13), (by norm_num : Nat.Prime 43), (by norm_num : Nat.Prime 4723)])
    (by norm_num) (by decide) (by decide)

theorem P10736923 : Nat.Prime 10736923 :=
  pratt 10736923 2 [(2, 1), (3, 1), (7, 1), (255641, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 3), (by norm_num : Nat.Prime 7), P255641])
    (by norm_num) (by decide) (by decide)

theorem P11625149 : Nat.Prime 11625149 :=
  pratt 11625149 2 [(2, 2), (1093, 1), (2659, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 1093), (by norm_num : Nat.Prime 2659)])
    (by norm_num) (by decide) (by decide)

theorem P12206989 : Nat.Prime 12206989 :=
  pratt 12206989 6 [(2, 2), (3, 2), (107, 1), (3169, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 3), (by norm_num : Nat.Prime 107), (by norm_num : Nat.Prime 3169)])
    (by norm_num) (by decide) (by decide)

theorem P12705841 : Nat.Prime 12705841 :=
  pratt 12705841 13 [(2, 4), (3, 2), (5, 1), (7, 1), (2521, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 3), (by norm_num : Nat.Prime 5), (by norm_num : Nat.Prime 7), (by norm_num : Nat.Prime 2521)])
    (by norm_num) (by decide) (by decide)

theorem P18391663 : Nat.Prime 18391663 :=
  pratt 18391663 3 [(2, 1), (3, 2), (1021759, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 3), P1021759])
    (by norm_num) (by decide) (by decide)

theorem P18769661 : Nat.Prime 18769661 :=
  pratt 18769661 2 [(2, 2), (5, 1), (7, 1), (13, 1), (10313, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 5), (by norm_num : Nat.Prime 7), (by norm_num : Nat.Prime 13), (by norm_num : Nat.Prime 10313)])
    (by norm_num) (by decide) (by decide)

theorem P19561667 : Nat.Prime 19561667 :=
  pratt 19561667 2 [(2, 1), (89, 1), (109897, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 89), P109897])
    (by norm_num) (by decide) (by decide)

theorem P19913863 : Nat.Prime 19913863 :=
  pratt 19913863 3 [(2, 1), (3, 1), (19, 1), (307, 1), (569, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 3), (by norm_num : Nat.Prime 19), (by norm_num : Nat.Prime 307), (by norm_num : Nat.Prime 569)])
    (by norm_num) (by decide) (by decide)

theorem P20464177 : Nat.Prime 20464177 :=
  pratt 20464177 5 [(2, 4), (3, 1), (47, 2), (193, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 3), (by norm_num : Nat.Prime 47), (by norm_num : Nat.Prime 193)])
    (by norm_num) (by decide) (by decide)

theorem P21295513 : Nat.Prime 21295513 :=
  pratt 21295513 5 [(2, 3), (3, 2), (7, 1), (29, 1), (31, 1), (47, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 3), (by norm_num : Nat.Prime 7), (by norm_num : Nat.Prime 29), (by norm_num : Nat.Prime 31), (by norm_num : Nat.Prime 47)])
    (by norm_num) (by decide) (by decide)

theorem P22494259 : Nat.Prime 22494259 :=
  pratt 22494259 2 [(2, 1), (3, 2), (1249681, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 3), P1249681])
    (by norm_num) (by decide) (by decide)

theorem P23371063 : Nat.Prime 23371063 :=
  pratt 23371063 5 [(2, 1), (3, 1), (11, 1), (13, 1), (27239, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 3), (by norm_num : Nat.Prime 11), (by norm_num : Nat.Prime 13), (by norm_num : Nat.Prime 27239)])
    (by norm_num) (by decide) (by decide)

theorem P29195021 : Nat.Prime 29195021 :=
  pratt 29195021 3 [(2, 2), (5, 1), (19, 1), (76829, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 5), (by norm_num : Nat.Prime 19), P76829])
    (by norm_num) (by decide) (by decide)

theorem P37665137 : Nat.Prime 37665137 :=
  pratt 37665137 3 [(2, 4), (137, 1), (17183, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 137), (by norm_num : Nat.Prime 17183)])
    (by norm_num) (by decide) (by decide)

theorem P45018097 : Nat.Prime 45018097 :=
  pratt 45018097 5 [(2, 4), (3, 1), (937877, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 3), P937877])
    (by norm_num) (by decide) (by decide)

theorem P53460923 : Nat.Prime 53460923 :=
  pratt 53460923 2 [(2, 1), (853, 1), (31337, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 853), (by norm_num : Nat.Prime 31337)])
    (by norm_num) (by decide) (by decide)

theorem P61678937 : Nat.Prime 61678937 :=
  pratt 61678937 3 [(2, 3), (11, 1), (700897, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 11), P700897])
    (by norm_num) (by decide) (by decide)

theorem P62227441 : Nat.Prime 62227441 :=
  pratt 62227441 7 [(2, 4), (3, 6), (5, 1), (11, 1), (97, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 3), (by norm_num : Nat.Prime 5), (by norm_num : Nat.Prime 11), (by norm_num : Nat.Prime 97)])
    (by norm_num) (by decide) (by decide)

theorem P67434473 : Nat.Prime 67434473 :=
  pratt 67434473 3 [(2, 3), (7, 1), (47, 1), (25621, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 7), (by norm_num : Nat.Prime 47), (by norm_num : Nat.Prime 25621)])
    (by norm_num) (by decide) (by decide)

theorem P72216271 : Nat.Prime 72216271 :=
  pratt 72216271 3 [(2, 1), (3, 2), (5, 1), (7, 1), (79, 1), (1451, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 3), (by norm_num : Nat.Prime 5), (by norm_num : Nat.Prime 7), (by norm_num : Nat.Prime 79), (by norm_num : Nat.Prime 1451)])
    (by norm_num) (by decide) (by decide)

theorem P74719213 : Nat.Prime 74719213 :=
  pratt 74719213 6 [(2, 2), (3, 1), (691, 1), (9011, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 3), (by norm_num : Nat.Prime 691), (by norm_num : Nat.Prime 9011)])
    (by norm_num) (by decide) (by decide)

theorem P94741909 : Nat.Prime 94741909 :=
  pratt 94741909 6 [(2, 2), (3, 1), (7895159, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 3), P7895159])
    (by norm_num) (by decide) (by decide)

theorem P100006561 : Nat.Prime 100006561 :=
  pratt 100006561 11 [(2, 5), (3, 2), (5, 1), (37, 1), (1877, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 3), (by norm_num : Nat.Prime 5), (by norm_num : Nat.Prime 37), (by norm_num : Nat.Prime 1877)])
    (by norm_num) (by decide) (by decide)

theorem P132360299 : Nat.Prime 132360299 :=
  pratt 132360299 2 [(2, 1), (7, 1), (101, 1), (93607, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 7), (by norm_num : Nat.Prime 101), P93607])
    (by norm_num) (by decide) (by decide)

theorem P173535463 : Nat.Prime 173535463 :=
  pratt 173535463 3 [(2, 1), (3, 2), (53, 1), (181903, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 3), (by norm_num : Nat.Prime 53), P181903])
    (by norm_num) (by decide) (by decide)

theorem P186799069 : Nat.Prime 186799069 :=
  pratt 186799069 2 [(2, 2), (3, 3), (1729621, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 3), P1729621])
    (by norm_num) (by decide) (by decide)

theorem P198178483 : Nat.Prime 198178483 :=
  pratt 198178483 3 [(2, 1), (3, 1), (1303, 1), (25349, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 3), (by norm_num : Nat.Prime 1303), (by norm_num : Nat.Prime 25349)])
    (by norm_num) (by decide) (by decide)

theorem P211209613 : Nat.Prime 211209613 :=
  pratt 211209613 2 [(2, 2), (3, 1), (137, 1), (128473, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 3), (by norm_num : Nat.Prime 137), P128473])
    (by norm_num) (by decide) (by decide)

theorem P212533589 : Nat.Prime 212533589 :=
  pratt 212533589 2 [(2, 2), (1423, 1), (37339, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 1423), (by norm_num : Nat.Prime 37339)])
    (by norm_num) (by decide) (by decide)

theorem P237763937 : Nat.Prime 237763937 :=
  pratt 237763937 3 [(2, 5), (53, 1), (140191, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 53), P140191])
    (by norm_num) (by decide) (by decide)

theorem P286780121 : Nat.Prime 286780121 :=
  pratt 286780121 3 [(2, 3), (5, 1), (11, 1), (59, 1), (11047, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 5), (by norm_num : Nat.Prime 11), (by norm_num : Nat.Prime 59), (by norm_num : Nat.Prime 11047)])
    (by norm_num) (by decide) (by decide)

theorem P289970017 : Nat.Prime 289970017 :=
  pratt 289970017 10 [(2, 5), (3, 1), (7, 1), (23, 1), (73, 1), (257, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 3), (by norm_num : Nat.Prime 7), (by norm_num : Nat.Prime 23), (by norm_num : Nat.Prime 73), (by norm_num : Nat.Prime 257)])
    (by norm_num) (by decide) (by decide)

theorem P329624731 : Nat.Prime 329624731 :=
  pratt 329624731 3 [(2, 1), (3, 2), (5, 1), (17, 2), (19, 1), (23, 1), (29, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 3), (by norm_num : Nat.Prime 5), (by norm_num : Nat.Prime 17), (by norm_num : Nat.Prime 19), (by norm_num : Nat.Prime 23), (by norm_num : Nat.Prime 29)])
    (by norm_num) (by decide) (by decide)

theorem P333336077 : Nat.Prime 333336077 :=
  pratt 333336077 2 [(2, 2), (19, 1), (59, 1), (79, 1), (941, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 19), (by norm_num : Nat.Prime 59), (by norm_num : Nat.Prime 79), (by norm_num : Nat.Prime 941)])
    (by norm_num) (by decide) (by decide)

theorem P342976651 : Nat.Prime 342976651 :=
  pratt 342976651 3 [(2, 1), (3, 1), (5, 2), (2286511, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 3), (by norm_num : Nat.Prime 5), P2286511])
    (by norm_num) (by decide) (by decide)

theorem P372457433 : Nat.Prime 372457433 :=
  pratt 372457433 3 [(2, 3), (283, 1), (164513, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 283), P164513])
    (by norm_num) (by decide) (by decide)

theorem P435746497 : Nat.Prime 435746497 :=
  pratt 435746497 5 [(2, 6), (3, 1), (53, 1), (42821, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 3), (by norm_num : Nat.Prime 53), (by norm_num : Nat.Prime 42821)])
    (by norm_num) (by decide) (by decide)

theorem P450180971 : Nat.Prime 450180971 :=
  pratt 450180971 2 [(2, 1), (5, 1), (45018097, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 5), P45018097])
    (by norm_num) (by decide) (by decide)

theorem P476889587 : Nat.Prime 476889587 :=
  pratt 476889587 2 [(2, 1), (353, 1), (675481, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 353), P675481])
    (by norm_num) (by decide) (by decide)

theorem P815730977 : Nat.Prime 815730977 :=
  pratt 815730977 3 [(2, 5), (229, 1), (111317, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 229), P111317])
    (by norm_num) (by decide) (by decide)

theorem P844838453 : Nat.Prime 844838453 :=
  pratt 844838453 2 [(2, 2), (211209613, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl
      exacts [Nat.prime_two, P211209613])
    (by norm_num) (by decide) (by decide)

theorem P965547841 : Nat.Prime 965547841 :=
  pratt 965547841 14 [(2, 6), (3, 1), (5, 1), (739, 1), (1361, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 3), (by norm_num : Nat.Prime 5), (by norm_num : Nat.Prime 739), (by norm_num : Nat.Prime 1361)])
    (by norm_num) (by decide) (by decide)

theorem P1177031059 : Nat.Prime 1177031059 :=
  pratt 1177031059 10 [(2, 1), (3, 1), (7, 2), (47, 1), (103, 1), (827, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 3), (by norm_num : Nat.Prime 7), (by norm_num : Nat.Prime 47), (by norm_num : Nat.Prime 103), (by norm_num : Nat.Prime 827)])
    (by norm_num) (by decide) (by decide)

theorem P1203195583 : Nat.Prime 1203195583 :=
  pratt 1203195583 3 [(2, 1), (3, 2), (47, 1), (193, 1), (7369, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 3), (by norm_num : Nat.Prime 47), (by norm_num : Nat.Prime 193), (by norm_num : Nat.Prime 7369)])
    (by norm_num) (by decide) (by decide)

theorem P1389219961 : Nat.Prime 1389219961 :=
  pratt 1389219961 61 [(2, 3), (3, 1), (5, 1), (19, 1), (609307, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 3), (by norm_num : Nat.Prime 5), (by norm_num : Nat.Prime 19), P609307])
    (by norm_num) (by decide) (by decide)

theorem P1415124287 : Nat.Prime 1415124287 :=
  pratt 1415124287 5 [(2, 1), (67, 1), (10560629, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 67), P10560629])
    (by norm_num) (by decide) (by decide)

theorem P1475795617 : Nat.Prime 1475795617 :=
  pratt 1475795617 15 [(2, 5), (3, 1), (29, 1), (37, 1), (14327, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 3), (by norm_num : Nat.Prime 29), (by norm_num : Nat.Prime 37), (by norm_num : Nat.Prime 14327)])
    (by norm_num) (by decide) (by decide)

theorem P1639868179 : Nat.Prime 1639868179 :=
  pratt 1639868179 2 [(2, 1), (3, 1), (13, 2), (17, 1), (95131, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 3), (by norm_num : Nat.Prime 13), (by norm_num : Nat.Prime 17), P95131])
    (by norm_num) (by decide) (by decide)

theorem P1991386301 : Nat.Prime 1991386301 :=
  pratt 1991386301 2 [(2, 2), (5, 2), (19913863, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 5), P19913863])
    (by norm_num) (by decide) (by decide)

theorem P2112660037 : Nat.Prime 2112660037 :=
  pratt 2112660037 5 [(2, 2), (3, 3), (19561667, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 3), P19561667])
    (by norm_num) (by decide) (by decide)

theorem P2127760849 : Nat.Prime 2127760849 :=
  pratt 2127760849 13 [(2, 4), (3, 2), (139, 1), (106303, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 3), (by norm_num : Nat.Prime 139), P106303])
    (by norm_num) (by decide) (by decide)

theorem P2267392817 : Nat.Prime 2267392817 :=
  pratt 2267392817 3 [(2, 4), (13, 1), (17, 1), (19, 1), (33749, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 13), (by norm_num : Nat.Prime 17), (by norm_num : Nat.Prime 19), (by norm_num : Nat.Prime 33749)])
    (by norm_num) (by decide) (by decide)

theorem P3798391967 : Nat.Prime 3798391967 :=
  pratt 3798391967 5 [(2, 1), (31387, 1), (60509, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 31387), (by norm_num : Nat.Prime 60509)])
    (by norm_num) (by decide) (by decide)

theorem P4190562223 : Nat.Prime 4190562223 :=
  pratt 4190562223 5 [(2, 1), (3, 1), (7, 2), (11, 1), (1295783, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 3), (by norm_num : Nat.Prime 7), (by norm_num : Nat.Prime 11), P1295783])
    (by norm_num) (by decide) (by decide)

theorem P4332976261 : Nat.Prime 4332976261 :=
  pratt 4332976261 2 [(2, 2), (3, 1), (5, 1), (72216271, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 3), (by norm_num : Nat.Prime 5), P72216271])
    (by norm_num) (by decide) (by decide)

theorem P6975822977 : Nat.Prime 6975822977 :=
  pratt 6975822977 3 [(2, 7), (17, 1), (619, 1), (5179, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 17), (by norm_num : Nat.Prime 619), (by norm_num : Nat.Prime 5179)])
    (by norm_num) (by decide) (by decide)

theorem P8630549297 : Nat.Prime 8630549297 :=
  pratt 8630549297 3 [(2, 4), (31, 1), (89, 1), (193, 1), (1013, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 31), (by norm_num : Nat.Prime 89), (by norm_num : Nat.Prime 193), (by norm_num : Nat.Prime 1013)])
    (by norm_num) (by decide) (by decide)

theorem P9267532097 : Nat.Prime 9267532097 :=
  pratt 9267532097 3 [(2, 6), (97, 1), (353, 1), (4229, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 97), (by norm_num : Nat.Prime 353), (by norm_num : Nat.Prime 4229)])
    (by norm_num) (by decide) (by decide)

theorem P9274839283 : Nat.Prime 9274839283 :=
  pratt 9274839283 2 [(2, 1), (3, 3), (47, 1), (3654389, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 3), (by norm_num : Nat.Prime 47), P3654389])
    (by norm_num) (by decide) (by decide)

theorem P11160813049 : Nat.Prime 11160813049 :=
  pratt 11160813049 19 [(2, 3), (3, 1), (7, 1), (11, 1), (107, 1), (56443, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 3), (by norm_num : Nat.Prime 7), (by norm_num : Nat.Prime 11), (by norm_num : Nat.Prime 107), (by norm_num : Nat.Prime 56443)])
    (by norm_num) (by decide) (by decide)

theorem P19811740019 : Nat.Prime 19811740019 :=
  pratt 19811740019 2 [(2, 1), (7, 1), (1415124287, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 7), P1415124287])
    (by norm_num) (by decide) (by decide)

theorem P20469775691 : Nat.Prime 20469775691 :=
  pratt 20469775691 6 [(2, 1), (5, 1), (7, 1), (13, 1), (22494259, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 5), (by norm_num : Nat.Prime 7), (by norm_num : Nat.Prime 13), P22494259])
    (by norm_num) (by decide) (by decide)

theorem P23352384941 : Nat.Prime 23352384941 :=
  pratt 23352384941 2 [(2, 2), (5, 1), (31, 1), (37665137, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 5), (by norm_num : Nat.Prime 31), P37665137])
    (by norm_num) (by decide) (by decide)

theorem P36287339573 : Nat.Prime 36287339573 :=
  pratt 36287339573 2 [(2, 2), (11, 1), (18749, 1), (43987, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 11), (by norm_num : Nat.Prime 18749), (by norm_num : Nat.Prime 43987)])
    (by norm_num) (by decide) (by decide)

theorem P37822859617 : Nat.Prime 37822859617 :=
  pratt 37822859617 5 [(2, 5), (3, 1), (1583, 1), (248887, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 3), (by norm_num : Nat.Prime 1583), P248887])
    (by norm_num) (by decide) (by decide)

theorem P37839636577 : Nat.Prime 37839636577 :=
  pratt 37839636577 10 [(2, 5), (3, 2), (7, 1), (18769661, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 3), (by norm_num : Nat.Prime 7), P18769661])
    (by norm_num) (by decide) (by decide)

theorem P38242411589 : Nat.Prime 38242411589 :=
  pratt 38242411589 2 [(2, 2), (7723, 1), (1237939, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 7723), P1237939])
    (by norm_num) (by decide) (by decide)

theorem P54875880097 : Nat.Prime 54875880097 :=
  pratt 54875880097 5 [(2, 5), (3, 1), (479, 1), (1193369, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 3), (by norm_num : Nat.Prime 479), P1193369])
    (by norm_num) (by decide) (by decide)

theorem P54876264161 : Nat.Prime 54876264161 :=
  pratt 54876264161 3 [(2, 5), (5, 1), (342976651, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 5), P342976651])
    (by norm_num) (by decide) (by decide)

theorem P58706835041 : Nat.Prime 58706835041 :=
  pratt 58706835041 3 [(2, 5), (5, 1), (7, 1), (89, 1), (588953, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 5), (by norm_num : Nat.Prime 7), (by norm_num : Nat.Prime 89), P588953])
    (by norm_num) (by decide) (by decide)

theorem P59005257029 : Nat.Prime 59005257029 :=
  pratt 59005257029 2 [(2, 2), (31, 1), (139, 1), (1427, 1), (2399, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 31), (by norm_num : Nat.Prime 139), (by norm_num : Nat.Prime 1427), (by norm_num : Nat.Prime 2399)])
    (by norm_num) (by decide) (by decide)

theorem P65460345413 : Nat.Prime 65460345413 :=
  pratt 65460345413 2 [(2, 2), (7, 1), (11, 1), (212533589, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 7), (by norm_num : Nat.Prime 11), P212533589])
    (by norm_num) (by decide) (by decide)

theorem P67798273769 : Nat.Prime 67798273769 :=
  pratt 67798273769 3 [(2, 3), (827, 1), (10247623, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 827), P10247623])
    (by norm_num) (by decide) (by decide)

theorem P110289673057 : Nat.Prime 110289673057 :=
  pratt 110289673057 5 [(2, 5), (3, 1), (107, 1), (10736923, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 3), (by norm_num : Nat.Prime 107), P10736923])
    (by norm_num) (by decide) (by decide)

theorem P117051071617 : Nat.Prime 117051071617 :=
  pratt 117051071617 5 [(2, 7), (3, 2), (293, 1), (541, 1), (641, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 3), (by norm_num : Nat.Prime 293), (by norm_num : Nat.Prime 541), (by norm_num : Nat.Prime 641)])
    (by norm_num) (by decide) (by decide)

theorem P152604667841 : Nat.Prime 152604667841 :=
  pratt 152604667841 3 [(2, 6), (5, 1), (476889587, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 5), P476889587])
    (by norm_num) (by decide) (by decide)

theorem P165060118037 : Nat.Prime 165060118037 :=
  pratt 165060118037 2 [(2, 2), (11, 1), (17, 1), (5701, 1), (38707, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 11), (by norm_num : Nat.Prime 17), (by norm_num : Nat.Prime 5701), (by norm_num : Nat.Prime 38707)])
    (by norm_num) (by decide) (by decide)

theorem P282529536481 : Nat.Prime 282529536481 :=
  pratt 282529536481 7 [(2, 5), (3, 2), (5, 1), (11527, 1), (17021, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 3), (by norm_num : Nat.Prime 5), (by norm_num : Nat.Prime 11527), (by norm_num : Nat.Prime 17021)])
    (by norm_num) (by decide) (by decide)

theorem P293350911599 : Nat.Prime 293350911599 :=
  pratt 293350911599 7 [(2, 1), (29123, 1), (5036413, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 29123), P5036413])
    (by norm_num) (by decide) (by decide)

theorem P377802004897 : Nat.Prime 377802004897 :=
  pratt 377802004897 5 [(2, 5), (3, 3), (983, 1), (444833, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 3), (by norm_num : Nat.Prime 983), P444833])
    (by norm_num) (by decide) (by decide)

theorem P379744169069 : Nat.Prime 379744169069 :=
  pratt 379744169069 2 [(2, 2), (11, 1), (8630549297, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 11), P8630549297])
    (by norm_num) (by decide) (by decide)

theorem P434063213197 : Nat.Prime 434063213197 :=
  pratt 434063213197 5 [(2, 2), (3, 1), (17, 1), (2127760849, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 3), (by norm_num : Nat.Prime 17), P2127760849])
    (by norm_num) (by decide) (by decide)

theorem P435448074877 : Nat.Prime 435448074877 :=
  pratt 435448074877 2 [(2, 2), (3, 1), (36287339573, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 3), P36287339573])
    (by norm_num) (by decide) (by decide)

theorem P500346412961 : Nat.Prime 500346412961 :=
  pratt 500346412961 3 [(2, 5), (5, 1), (269, 1), (11625149, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 5), (by norm_num : Nat.Prime 269), P11625149])
    (by norm_num) (by decide) (by decide)

theorem P524178091447 : Nat.Prime 524178091447 :=
  pratt 524178091447 3 [(2, 1), (3, 1), (23, 1), (3798391967, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 3), (by norm_num : Nat.Prime 23), P3798391967])
    (by norm_num) (by decide) (by decide)

theorem P586701823199 : Nat.Prime 586701823199 :=
  pratt 586701823199 7 [(2, 1), (293350911599, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl
      exacts [Nat.prime_two, P293350911599])
    (by norm_num) (by decide) (by decide)

theorem P1384974571007 : Nat.Prime 1384974571007 :=
  pratt 1384974571007 5 [(2, 1), (13, 1), (19, 1), (137, 1), (20464177, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 13), (by norm_num : Nat.Prime 19), (by norm_num : Nat.Prime 137), P20464177])
    (by norm_num) (by decide) (by decide)

theorem P1786008263777 : Nat.Prime 1786008263777 :=
  pratt 1786008263777 6 [(2, 5), (11, 1), (44491, 1), (114043, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 11), (by norm_num : Nat.Prime 44491), P114043])
    (by norm_num) (by decide) (by decide)

theorem P2971082124667 : Nat.Prime 2971082124667 :=
  pratt 2971082124667 13 [(2, 1), (3, 2), (165060118037, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 3), P165060118037])
    (by norm_num) (by decide) (by decide)

theorem P3126506770837 : Nat.Prime 3126506770837 :=
  pratt 3126506770837 2 [(2, 2), (3, 3), (159553, 1), (181439, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 3), P159553, P181439])
    (by norm_num) (by decide) (by decide)

theorem P3512481133537 : Nat.Prime 3512481133537 :=
  pratt 3512481133537 5 [(2, 5), (3, 2), (37, 1), (329624731, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 3), (by norm_num : Nat.Prime 37), P329624731])
    (by norm_num) (by decide) (by decide)

theorem P6553605764801 : Nat.Prime 6553605764801 :=
  pratt 6553605764801 3 [(2, 6), (5, 2), (19, 1), (83, 1), (2597339, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 5), (by norm_num : Nat.Prime 19), (by norm_num : Nat.Prime 83), P2597339])
    (by norm_num) (by decide) (by decide)

theorem P6800576166919 : Nat.Prime 6800576166919 :=
  pratt 6800576166919 3 [(2, 1), (3, 2), (127, 1), (7621, 1), (390353, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 3), (by norm_num : Nat.Prime 127), (by norm_num : Nat.Prime 7621), P390353])
    (by norm_num) (by decide) (by decide)

theorem P7192740593261 : Nat.Prime 7192740593261 :=
  pratt 7192740593261 3 [(2, 2), (5, 1), (83, 1), (4332976261, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 5), (by norm_num : Nat.Prime 83), P4332976261])
    (by norm_num) (by decide) (by decide)

theorem P7985025229121 : Nat.Prime 7985025229121 :=
  pratt 7985025229121 6 [(2, 6), (5, 1), (401, 1), (62227441, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 5), (by norm_num : Nat.Prime 401), P62227441])
    (by norm_num) (by decide) (by decide)

theorem P14048224015841 : Nat.Prime 14048224015841 :=
  pratt 14048224015841 3 [(2, 5), (5, 1), (7, 1), (19, 1), (31, 1), (21295513, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 5), (by norm_num : Nat.Prime 7), (by norm_num : Nat.Prime 19), (by norm_num : Nat.Prime 31), P21295513])
    (by norm_num) (by decide) (by decide)

theorem P17094357892903 : Nat.Prime 17094357892903 :=
  pratt 17094357892903 3 [(2, 1), (3, 1), (971093, 1), (2933869, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 3), P971093, P2933869])
    (by norm_num) (by decide) (by decide)

theorem P17698189252619 : Nat.Prime 17698189252619 :=
  pratt 17698189252619 2 [(2, 1), (7, 1), (53, 1), (73, 1), (223, 1), (751, 1), (1951, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 7), (by norm_num : Nat.Prime 53), (by norm_num : Nat.Prime 73), (by norm_num : Nat.Prime 223), (by norm_num : Nat.Prime 751), (by norm_num : Nat.Prime 1951)])
    (by norm_num) (by decide) (by decide)

theorem P24600134523649 : Nat.Prime 24600134523649 :=
  pratt 24600134523649 7 [(2, 8), (3, 1), (2521, 1), (12705841, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 3), (by norm_num : Nat.Prime 2521), P12705841])
    (by norm_num) (by decide) (by decide)

theorem P28179280819681 : Nat.Prime 28179280819681 :=
  pratt 28179280819681 7 [(2, 5), (3, 1), (5, 1), (58706835041, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 3), (by norm_num : Nat.Prime 5), P58706835041])
    (by norm_num) (by decide) (by decide)

theorem P28179494787937 : Nat.Prime 28179494787937 :=
  pratt 28179494787937 5 [(2, 5), (3, 1), (179, 1), (1639868179, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 3), (by norm_num : Nat.Prime 179), P1639868179])
    (by norm_num) (by decide) (by decide)

theorem P32988804202973 : Nat.Prime 32988804202973 :=
  pratt 32988804202973 2 [(2, 2), (19, 1), (434063213197, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 19), P434063213197])
    (by norm_num) (by decide) (by decide)

theorem P83733937890881 : Nat.Prime 83733937890881 :=
  pratt 83733937890881 3 [(2, 6), (5, 1), (269, 1), (12377, 1), (78593, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 5), (by norm_num : Nat.Prime 269), (by norm_num : Nat.Prime 12377), P78593])
    (by norm_num) (by decide) (by decide)

theorem P128063081724577 : Nat.Prime 128063081724577 :=
  pratt 128063081724577 10 [(2, 5), (3, 1), (2287, 1), (3461, 1), (168533, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 3), (by norm_num : Nat.Prime 2287), (by norm_num : Nat.Prime 3461), P168533])
    (by norm_num) (by decide) (by decide)

theorem P128063087482817 : Nat.Prime 128063087482817 :=
  pratt 128063087482817 3 [(2, 6), (101, 1), (19811740019, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 101), P19811740019])
    (by norm_num) (by decide) (by decide)

theorem P128063296076897 : Nat.Prime 128063296076897 :=
  pratt 128063296076897 3 [(2, 5), (2531, 1), (34337, 1), (46049, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 2531), (by norm_num : Nat.Prime 34337), (by norm_num : Nat.Prime 46049)])
    (by norm_num) (by decide) (by decide)

theorem P146830437669857 : Nat.Prime 146830437669857 :=
  pratt 146830437669857 3 [(2, 5), (137, 1), (193, 1), (173535463, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 137), (by norm_num : Nat.Prime 193), P173535463])
    (by norm_num) (by decide) (by decide)

theorem P191707314676897 : Nat.Prime 191707314676897 :=
  pratt 191707314676897 5 [(2, 5), (3, 1), (29, 1), (2131, 1), (2741, 1), (11789, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 3), (by norm_num : Nat.Prime 29), (by norm_num : Nat.Prime 2131), (by norm_num : Nat.Prime 2741), (by norm_num : Nat.Prime 11789)])
    (by norm_num) (by decide) (by decide)

theorem P197932825217839 : Nat.Prime 197932825217839 :=
  pratt 197932825217839 3 [(2, 1), (3, 1), (32988804202973, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 3), P32988804202973])
    (by norm_num) (by decide) (by decide)

theorem P281481952468097 : Nat.Prime 281481952468097 :=
  pratt 281481952468097 3 [(2, 7), (17, 1), (19, 1), (9661, 1), (704719, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 17), (by norm_num : Nat.Prime 19), (by norm_num : Nat.Prime 9661), P704719])
    (by norm_num) (by decide) (by decide)

theorem P352021093919401 : Nat.Prime 352021093919401 :=
  pratt 352021093919401 19 [(2, 3), (3, 1), (5, 2), (586701823199, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 3), (by norm_num : Nat.Prime 5), P586701823199])
    (by norm_num) (by decide) (by decide)

theorem P365776382896681 : Nat.Prime 365776382896681 :=
  pratt 365776382896681 19 [(2, 3), (3, 1), (5, 1), (7, 1), (435448074877, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 3), (by norm_num : Nat.Prime 5), (by norm_num : Nat.Prime 7), P435448074877])
    (by norm_num) (by decide) (by decide)

theorem P513798374428897 : Nat.Prime 513798374428897 :=
  pratt 513798374428897 5 [(2, 5), (3, 1), (19, 1), (4567, 1), (61678937, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 3), (by norm_num : Nat.Prime 19), (by norm_num : Nat.Prime 4567), P61678937])
    (by norm_num) (by decide) (by decide)

theorem P645753532925377 : Nat.Prime 645753532925377 :=
  pratt 645753532925377 5 [(2, 6), (3, 2), (19, 1), (59005257029, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 3), (by norm_num : Nat.Prime 19), P59005257029])
    (by norm_num) (by decide) (by decide)

theorem P645753961227457 : Nat.Prime 645753961227457 :=
  pratt 645753961227457 7 [(2, 6), (3, 2), (1327, 1), (844838453, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 3), (by norm_num : Nat.Prime 1327), P844838453])
    (by norm_num) (by decide) (by decide)

theorem P1235736291547937 : Nat.Prime 1235736291547937 :=
  pratt 1235736291547937 3 [(2, 5), (103681, 1), (372457433, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl
      exacts [Nat.prime_two, P103681, P372457433])
    (by norm_num) (by decide) (by decide)

theorem P1517108811586177 : Nat.Prime 1517108811586177 :=
  pratt 1517108811586177 11 [(2, 7), (3, 1), (323651, 1), (12206989, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 3), P323651, P12206989])
    (by norm_num) (by decide) (by decide)

theorem P1722009416655431 : Nat.Prime 1722009416655431 :=
  pratt 1722009416655431 7 [(2, 1), (5, 1), (7, 1), (24600134523649, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 5), (by norm_num : Nat.Prime 7), P24600134523649])
    (by norm_num) (by decide) (by decide)

theorem P2082253509377443 : Nat.Prime 2082253509377443 :=
  pratt 2082253509377443 2 [(2, 1), (3, 2), (37, 1), (3126506770837, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 3), (by norm_num : Nat.Prime 37), P3126506770837])
    (by norm_num) (by decide) (by decide)

theorem P2252292232204577 : Nat.Prime 2252292232204577 :=
  pratt 2252292232204577 3 [(2, 5), (242729, 1), (289970017, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl
      exacts [Nat.prime_two, P242729, P289970017])
    (by norm_num) (by decide) (by decide)

theorem P2724905267167841 : Nat.Prime 2724905267167841 :=
  pratt 2724905267167841 3 [(2, 5), (5, 1), (17, 1), (31, 1), (173, 1), (186799069, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 5), (by norm_num : Nat.Prime 17), (by norm_num : Nat.Prime 31), (by norm_num : Nat.Prime 173), P186799069])
    (by norm_num) (by decide) (by decide)

theorem P2992180086796577 : Nat.Prime 2992180086796577 :=
  pratt 2992180086796577 5 [(2, 5), (13, 1), (7192740593261, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 13), P7192740593261])
    (by norm_num) (by decide) (by decide)

theorem P3282116715437377 : Nat.Prime 3282116715437377 :=
  pratt 3282116715437377 5 [(2, 6), (3, 1), (17094357892903, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 3), P17094357892903])
    (by norm_num) (by decide) (by decide)

theorem P3282116732214337 : Nat.Prime 3282116732214337 :=
  pratt 3282116732214337 7 [(2, 6), (3, 2), (149, 1), (38242411589, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 3), (by norm_num : Nat.Prime 149), P38242411589])
    (by norm_num) (by decide) (by decide)

theorem P3596345248061857 : Nat.Prime 3596345248061857 :=
  pratt 3596345248061857 5 [(2, 5), (3, 1), (37, 1), (237233, 1), (4267891, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 3), (by norm_num : Nat.Prime 37), P237233, P4267891])
    (by norm_num) (by decide) (by decide)

theorem P4304672314358881 : Nat.Prime 4304672314358881 :=
  pratt 4304672314358881 7 [(2, 5), (3, 1), (5, 1), (137, 1), (65460345413, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 3), (by norm_num : Nat.Prime 5), (by norm_num : Nat.Prime 137), P65460345413])
    (by norm_num) (by decide) (by decide)

theorem P4355476286198867 : Nat.Prime 4355476286198867 :=
  pratt 4355476286198867 2 [(2, 1), (557, 1), (1929163, 1), (2026663, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 557), P1929163, P2026663])
    (by norm_num) (by decide) (by decide)

theorem P5132188731766241 : Nat.Prime 5132188731766241 :=
  pratt 5132188731766241 11 [(2, 5), (5, 1), (599993, 1), (53460923, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 5), P599993, P53460923])
    (by norm_num) (by decide) (by decide)

theorem P5159688515804897 : Nat.Prime 5159688515804897 :=
  pratt 5159688515804897 3 [(2, 5), (14447, 1), (11160813049, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 14447), P11160813049])
    (by norm_num) (by decide) (by decide)

theorem P7213895795603137 : Nat.Prime 7213895795603137 :=
  pratt 7213895795603137 15 [(2, 6), (3, 1), (4051, 1), (9274839283, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 3), (by norm_num : Nat.Prime 4051), P9274839283])
    (by norm_num) (by decide) (by decide)

theorem P7837434024358657 : Nat.Prime 7837434024358657 :=
  pratt 7837434024358657 5 [(2, 8), (3, 1), (19, 1), (23, 1), (23352384941, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 3), (by norm_num : Nat.Prime 19), (by norm_num : Nat.Prime 23), P23352384941])
    (by norm_num) (by decide) (by decide)

theorem P8176563434709979 : Nat.Prime 8176563434709979 :=
  pratt 8176563434709979 3 [(2, 1), (3, 1), (7, 1), (11, 1), (17698189252619, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 3), (by norm_num : Nat.Prime 7), (by norm_num : Nat.Prime 11), P17698189252619])
    (by norm_num) (by decide) (by decide)

theorem P12667700813941697 : Nat.Prime 12667700813941697 :=
  pratt 12667700813941697 3 [(2, 6), (197932825217839, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl
      exacts [Nat.prime_two, P197932825217839])
    (by norm_num) (by decide) (by decide)

theorem P12667700830653377 : Nat.Prime 12667700830653377 :=
  pratt 12667700830653377 3 [(2, 6), (149, 1), (317, 1), (4190562223, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 149), (by norm_num : Nat.Prime 317), P4190562223])
    (by norm_num) (by decide) (by decide)

theorem P13685690547099457 : Nat.Prime 13685690547099457 :=
  pratt 13685690547099457 10 [(2, 6), (3, 1), (73823, 1), (965547841, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 3), P73823, P965547841])
    (by norm_num) (by decide) (by decide)

theorem P17182239600317537 : Nat.Prime 17182239600317537 :=
  pratt 17182239600317537 3 [(2, 5), (18391663, 1), (29195021, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl
      exacts [Nat.prime_two, P18391663, P29195021])
    (by norm_num) (by decide) (by decide)

theorem P19925626418581537 : Nat.Prime 19925626418581537 :=
  pratt 19925626418581537 5 [(2, 5), (3, 3), (19, 1), (29, 1), (27283, 1), (1534103, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 3), (by norm_num : Nat.Prime 19), (by norm_num : Nat.Prime 29), (by norm_num : Nat.Prime 27283), P1534103])
    (by norm_num) (by decide) (by decide)

theorem P19925652016901921 : Nat.Prime 19925652016901921 :=
  pratt 19925652016901921 3 [(2, 5), (5, 1), (23, 1), (2719, 1), (1991386301, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 5), (by norm_num : Nat.Prime 23), (by norm_num : Nat.Prime 2719), P1991386301])
    (by norm_num) (by decide) (by decide)

theorem P24759631763338721 : Nat.Prime 24759631763338721 :=
  pratt 24759631763338721 3 [(2, 5), (5, 1), (199, 1), (183383, 1), (4240451, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 5), (by norm_num : Nat.Prime 199), P183383, P4240451])
    (by norm_num) (by decide) (by decide)

theorem P24759631977306977 : Nat.Prime 24759631977306977 :=
  pratt 24759631977306977 3 [(2, 5), (366239, 1), (2112660037, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl
      exacts [Nat.prime_two, P366239, P2112660037])
    (by norm_num) (by decide) (by decide)

theorem P35114532758081377 : Nat.Prime 35114532758081377 :=
  pratt 35114532758081377 7 [(2, 5), (3, 1), (365776382896681, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 3), P365776382896681])
    (by norm_num) (by decide) (by decide)

theorem P37588592026706177 : Nat.Prime 37588592026706177 :=
  pratt 37588592026706177 3 [(2, 8), (59, 8)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 59)])
    (by norm_num) (by decide) (by decide)

theorem P49077072127310497 : Nat.Prime 49077072127310497 :=
  pratt 49077072127310497 5 [(2, 5), (3, 1), (29, 1), (97, 1), (101, 1), (131, 1), (1009, 1), (13613, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 3), (by norm_num : Nat.Prime 29), (by norm_num : Nat.Prime 97), (by norm_num : Nat.Prime 101), (by norm_num : Nat.Prime 131), (by norm_num : Nat.Prime 1009), (by norm_num : Nat.Prime 13613)])
    (by norm_num) (by decide) (by decide)

theorem P49077072127694561 : Nat.Prime 49077072127694561 :=
  pratt 49077072127694561 3 [(2, 5), (5, 1), (1069571, 1), (286780121, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 5), P1069571, P286780121])
    (by norm_num) (by decide) (by decide)

theorem P59604644777070241 : Nat.Prime 59604644777070241 :=
  pratt 59604644777070241 22 [(2, 5), (3, 2), (5, 1), (109, 1), (379744169069, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 3), (by norm_num : Nat.Prime 5), (by norm_num : Nat.Prime 109), P379744169069])
    (by norm_num) (by decide) (by decide)

theorem P63527886724242817 : Nat.Prime 63527886724242817 :=
  pratt 63527886724242817 5 [(2, 7), (3, 2), (19, 1), (107, 1), (1019, 1), (1979, 1), (13451, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 3), (by norm_num : Nat.Prime 19), (by norm_num : Nat.Prime 107), (by norm_num : Nat.Prime 1019), (by norm_num : Nat.Prime 1979), (by norm_num : Nat.Prime 13451)])
    (by norm_num) (by decide) (by decide)

theorem P86730203470685857 : Nat.Prime 86730203470685857 :=
  pratt 86730203470685857 5 [(2, 5), (3, 1), (4558717, 1), (198178483, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 3), P4558717, P198178483])
    (by norm_num) (by decide) (by decide)

theorem P92170395205042177 : Nat.Prime 92170395205042177 :=
  pratt 92170395205042177 15 [(2, 16), (3, 8), (11, 8)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 3), (by norm_num : Nat.Prime 11)])
    (by norm_num) (by decide) (by decide)

theorem P103953328017390721 : Nat.Prime 103953328017390721 :=
  pratt 103953328017390721 79 [(2, 7), (3, 3), (5, 1), (11, 1), (59, 1), (8929, 1), (1038119, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 3), (by norm_num : Nat.Prime 5), (by norm_num : Nat.Prime 11), (by norm_num : Nat.Prime 59), (by norm_num : Nat.Prime 8929), P1038119])
    (by norm_num) (by decide) (by decide)

theorem P110324041982857921 : Nat.Prime 110324041982857921 :=
  pratt 110324041982857921 29 [(2, 6), (3, 1), (5, 1), (7, 1), (223, 1), (7411, 1), (9933887, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 3), (by norm_num : Nat.Prime 5), (by norm_num : Nat.Prime 7), (by norm_num : Nat.Prime 223), (by norm_num : Nat.Prime 7411), P9933887])
    (by norm_num) (by decide) (by decide)

theorem P124097929967680577 : Nat.Prime 124097929967680577 :=
  pratt 124097929967680577 3 [(2, 6), (163, 1), (8563, 1), (1389219961, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 163), (by norm_num : Nat.Prime 8563), P1389219961])
    (by norm_num) (by decide) (by decide)

theorem P147578905600000001 : Nat.Prime 147578905600000001 :=
  pratt 147578905600000001 11 [(2, 16), (5, 8), (7, 8)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 5), (by norm_num : Nat.Prime 7)])
    (by norm_num) (by decide) (by decide)

theorem P156227637581718817 : Nat.Prime 156227637581718817 :=
  pratt 156227637581718817 10 [(2, 5), (3, 1), (6844483, 1), (237763937, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 3), P6844483, P237763937])
    (by norm_num) (by decide) (by decide)

theorem P165312903998921377 : Nat.Prime 165312903998921377 :=
  pratt 165312903998921377 5 [(2, 5), (3, 1), (1722009416655431, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 3), P1722009416655431])
    (by norm_num) (by decide) (by decide)

theorem P165312982309900097 : Nat.Prime 165312982309900097 :=
  pratt 165312982309900097 3 [(2, 6), (7, 2), (29, 1), (6571, 1), (10957, 1), (25247, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 7), (by norm_num : Nat.Prime 29), (by norm_num : Nat.Prime 6571), (by norm_num : Nat.Prime 10957), (by norm_num : Nat.Prime 25247)])
    (by norm_num) (by decide) (by decide)

theorem P184884265870793857 : Nat.Prime 184884265870793857 :=
  pratt 184884265870793857 10 [(2, 7), (3, 2), (17, 1), (67, 1), (6029, 1), (23371063, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 3), (by norm_num : Nat.Prime 17), (by norm_num : Nat.Prime 67), (by norm_num : Nat.Prime 6029), P23371063])
    (by norm_num) (by decide) (by decide)

theorem P195408755062890881 : Nat.Prime 195408755062890881 :=
  pratt 195408755062890881 6 [(2, 7), (5, 1), (7, 1), (19, 1), (71, 1), (97, 1), (333336077, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 5), (by norm_num : Nat.Prime 7), (by norm_num : Nat.Prime 19), (by norm_num : Nat.Prime 71), (by norm_num : Nat.Prime 97), P333336077])
    (by norm_num) (by decide) (by decide)

theorem P218041312343025697 : Nat.Prime 218041312343025697 :=
  pratt 218041312343025697 5 [(2, 5), (3, 1), (7, 1), (619, 1), (524178091447, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 3), (by norm_num : Nat.Prime 7), (by norm_num : Nat.Prime 619), P524178091447])
    (by norm_num) (by decide) (by decide)

theorem P230193853497931457 : Nat.Prime 230193853497931457 :=
  pratt 230193853497931457 3 [(2, 6), (7, 2), (53, 1), (1384974571007, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 7), (by norm_num : Nat.Prime 53), P1384974571007])
    (by norm_num) (by decide) (by decide)

theorem P284936905588473857 : Nat.Prime 284936905588473857 :=
  pratt 284936905588473857 3 [(2, 24), (19, 8)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 19)])
    (by norm_num) (by decide) (by decide)

theorem P300283485802190017 : Nat.Prime 300283485802190017 :=
  pratt 300283485802190017 5 [(2, 6), (3, 1), (7, 1), (83, 1), (2287, 1), (1177031059, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 3), (by norm_num : Nat.Prime 7), (by norm_num : Nat.Prime 83), (by norm_num : Nat.Prime 2287), P1177031059])
    (by norm_num) (by decide) (by decide)

theorem P300283509926400961 : Nat.Prime 300283509926400961 :=
  pratt 300283509926400961 19 [(2, 6), (3, 1), (5, 1), (1373, 1), (3049, 1), (74719213, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 3), (by norm_num : Nat.Prime 5), (by norm_num : Nat.Prime 1373), (by norm_num : Nat.Prime 3049), P74719213])
    (by norm_num) (by decide) (by decide)

theorem P333160561500390881 : Nat.Prime 333160561500390881 :=
  pratt 333160561500390881 6 [(2, 5), (5, 1), (2082253509377443, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 5), P2082253509377443])
    (by norm_num) (by decide) (by decide)

theorem P388379855336470241 : Nat.Prime 388379855336470241 :=
  pratt 388379855336470241 3 [(2, 5), (5, 1), (19, 1), (43, 1), (2971082124667, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 5), (by norm_num : Nat.Prime 19), (by norm_num : Nat.Prime 43), P2971082124667])
    (by norm_num) (by decide) (by decide)

theorem P498311439918121121 : Nat.Prime 498311439918121121 :=
  pratt 498311439918121121 3 [(2, 5), (5, 1), (1277, 1), (2027, 1), (1203195583, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 5), (by norm_num : Nat.Prime 1277), (by norm_num : Nat.Prime 2027), P1203195583])
    (by norm_num) (by decide) (by decide)

theorem P523300059821438657 : Nat.Prime 523300059821438657 :=
  pratt 523300059821438657 3 [(2, 6), (8176563434709979, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl
      exacts [Nat.prime_two, P8176563434709979])
    (by norm_num) (by decide) (by decide)

theorem P576589063302985121 : Nat.Prime 576589063302985121 :=
  pratt 576589063302985121 3 [(2, 5), (5, 1), (23, 1), (2311, 1), (67798273769, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 5), (by norm_num : Nat.Prime 23), (by norm_num : Nat.Prime 2311), P67798273769])
    (by norm_num) (by decide) (by decide)

theorem P697575744105764801 : Nat.Prime 697575744105764801 :=
  pratt 697575744105764801 3 [(2, 6), (5, 2), (53, 1), (199, 1), (613, 1), (67434473, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 5), (by norm_num : Nat.Prime 53), (by norm_num : Nat.Prime 199), (by norm_num : Nat.Prime 613), P67434473])
    (by norm_num) (by decide) (by decide)

theorem P765997900368616577 : Nat.Prime 765997900368616577 :=
  pratt 765997900368616577 3 [(2, 7), (17, 1), (352021093919401, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 17), P352021093919401])
    (by norm_num) (by decide) (by decide)

theorem P802359178477771297 : Nat.Prime 802359178477771297 :=
  pratt 802359178477771297 5 [(2, 5), (3, 1), (1229, 1), (6800576166919, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 3), (by norm_num : Nat.Prime 1229), P6800576166919])
    (by norm_num) (by decide) (by decide)

theorem P802359204076091681 : Nat.Prime 802359204076091681 :=
  pratt 802359204076091681 3 [(2, 5), (5, 1), (617, 1), (877, 1), (9267532097, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 5), (by norm_num : Nat.Prime 617), (by norm_num : Nat.Prime 877), P9267532097])
    (by norm_num) (by decide) (by decide)

theorem P920664383502546401 : Nat.Prime 920664383502546401 :=
  pratt 920664383502546401 3 [(2, 5), (5, 2), (2556373, 1), (450180971, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 5), P2556373, P450180971])
    (by norm_num) (by decide) (by decide)

theorem P1053960293183681057 : Nat.Prime 1053960293183681057 :=
  pratt 1053960293183681057 3 [(2, 5), (151, 1), (96199, 1), (2267392817, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 151), P96199, P2267392817])
    (by norm_num) (by decide) (by decide)

theorem P1151936657825180257 : Nat.Prime 1151936657825180257 :=
  pratt 1151936657825180257 10 [(2, 5), (3, 2), (23, 1), (29, 1), (71, 1), (130973, 1), (644867, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 3), (by norm_num : Nat.Prime 23), (by norm_num : Nat.Prime 29), (by norm_num : Nat.Prime 71), P130973, P644867])
    (by norm_num) (by decide) (by decide)

theorem P1203846470694795937 : Nat.Prime 1203846470694795937 :=
  pratt 1203846470694795937 5 [(2, 5), (3, 1), (94741909, 1), (132360299, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 3), P94741909, P132360299])
    (by norm_num) (by decide) (by decide)

theorem P1560496482708215617 : Nat.Prime 1560496482708215617 :=
  pratt 1560496482708215617 5 [(2, 6), (3, 3), (157, 1), (281, 1), (20469775691, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 3), (by norm_num : Nat.Prime 157), (by norm_num : Nat.Prime 281), P20469775691])
    (by norm_num) (by decide) (by decide)

theorem P1628150074335205537 : Nat.Prime 1628150074335205537 :=
  pratt 1628150074335205537 5 [(2, 5), (3, 1), (163, 1), (313, 1), (396719, 1), (837931, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 3), (by norm_num : Nat.Prime 163), (by norm_num : Nat.Prime 313), P396719, P837931])
    (by norm_num) (by decide) (by decide)

theorem P2090628617375456161 : Nat.Prime 2090628617375456161 :=
  pratt 2090628617375456161 21 [(2, 5), (3, 1), (5, 1), (4355476286198867, 1)] (by norm_num) (by norm_num)
    (fun f hf => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      exacts [Nat.prime_two, (by norm_num : Nat.Prime 3), (by norm_num : Nat.Prime 5), P4355476286198867])
    (by norm_num) (by decide) (by decide)

theorem W1 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 1 ∧ Nat.Prime (x ^ 8 + (2 * 1 + 1 - x) ^ 8) :=
  ⟨1, by norm_num, by norm_num, by
    rw [show (1 : ℕ) ^ 8 + (2 * 1 + 1 - 1) ^ 8 = 257 by norm_num]
    exact (by norm_num : Nat.Prime 257)⟩

theorem W2 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2 ∧ Nat.Prime (x ^ 8 + (2 * 2 + 1 - x) ^ 8) :=
  ⟨1, by norm_num, by norm_num, by
    rw [show (1 : ℕ) ^ 8 + (2 * 2 + 1 - 1) ^ 8 = 65537 by norm_num]
    exact P65537⟩

theorem W5 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 5 ∧ Nat.Prime (x ^ 8 + (2 * 5 + 1 - x) ^ 8) :=
  ⟨5, by norm_num, by norm_num, by
    rw [show (5 : ℕ) ^ 8 + (2 * 5 + 1 - 5) ^ 8 = 2070241 by norm_num]
    exact P2070241⟩

theorem W6 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 6 ∧ Nat.Prime (x ^ 8 + (2 * 6 + 1 - x) ^ 8) :=
  ⟨3, by norm_num, by norm_num, by
    rw [show (3 : ℕ) ^ 8 + (2 * 6 + 1 - 3) ^ 8 = 100006561 by norm_num]
    exact P100006561⟩

theorem W7 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 7 ∧ Nat.Prime (x ^ 8 + (2 * 7 + 1 - x) ^ 8) :=
  ⟨2, by norm_num, by norm_num, by
    rw [show (2 : ℕ) ^ 8 + (2 * 7 + 1 - 2) ^ 8 = 815730977 by norm_num]
    exact P815730977⟩

theorem W8 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 8 ∧ Nat.Prime (x ^ 8 + (2 * 8 + 1 - x) ^ 8) :=
  ⟨3, by norm_num, by norm_num, by
    rw [show (3 : ℕ) ^ 8 + (2 * 8 + 1 - 3) ^ 8 = 1475795617 by norm_num]
    exact P1475795617⟩

theorem W9 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 9 ∧ Nat.Prime (x ^ 8 + (2 * 9 + 1 - x) ^ 8) :=
  ⟨7, by norm_num, by norm_num, by
    rw [show (7 : ℕ) ^ 8 + (2 * 9 + 1 - 7) ^ 8 = 435746497 by norm_num]
    exact P435746497⟩

theorem W10 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 10 ∧ Nat.Prime (x ^ 8 + (2 * 10 + 1 - x) ^ 8) :=
  ⟨4, by norm_num, by norm_num, by
    rw [show (4 : ℕ) ^ 8 + (2 * 10 + 1 - 4) ^ 8 = 6975822977 by norm_num]
    exact P6975822977⟩

theorem W11 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 11 ∧ Nat.Prime (x ^ 8 + (2 * 11 + 1 - x) ^ 8) :=
  ⟨2, by norm_num, by norm_num, by
    rw [show (2 : ℕ) ^ 8 + (2 * 11 + 1 - 2) ^ 8 = 37822859617 by norm_num]
    exact P37822859617⟩

theorem W12 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 12 ∧ Nat.Prime (x ^ 8 + (2 * 12 + 1 - x) ^ 8) :=
  ⟨3, by norm_num, by norm_num, by
    rw [show (3 : ℕ) ^ 8 + (2 * 12 + 1 - 3) ^ 8 = 54875880097 by norm_num]
    exact P54875880097⟩

theorem W13 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 13 ∧ Nat.Prime (x ^ 8 + (2 * 13 + 1 - x) ^ 8) :=
  ⟨5, by norm_num, by norm_num, by
    rw [show (5 : ℕ) ^ 8 + (2 * 13 + 1 - 5) ^ 8 = 54876264161 by norm_num]
    exact P54876264161⟩

theorem W14 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 14 ∧ Nat.Prime (x ^ 8 + (2 * 14 + 1 - x) ^ 8) :=
  ⟨8, by norm_num, by norm_num, by
    rw [show (8 : ℕ) ^ 8 + (2 * 14 + 1 - 8) ^ 8 = 37839636577 by norm_num]
    exact P37839636577⟩

theorem W15 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 15 ∧ Nat.Prime (x ^ 8 + (2 * 15 + 1 - x) ^ 8) :=
  ⟨3, by norm_num, by norm_num, by
    rw [show (3 : ℕ) ^ 8 + (2 * 15 + 1 - 3) ^ 8 = 377802004897 by norm_num]
    exact P377802004897⟩

theorem W16 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 16 ∧ Nat.Prime (x ^ 8 + (2 * 16 + 1 - x) ^ 8) :=
  ⟨8, by norm_num, by norm_num, by
    rw [show (8 : ℕ) ^ 8 + (2 * 16 + 1 - 8) ^ 8 = 152604667841 by norm_num]
    exact P152604667841⟩

theorem W17 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 17 ∧ Nat.Prime (x ^ 8 + (2 * 17 + 1 - x) ^ 8) :=
  ⟨11, by norm_num, by norm_num, by
    rw [show (11 : ℕ) ^ 8 + (2 * 17 + 1 - 11) ^ 8 = 110289673057 by norm_num]
    exact P110289673057⟩

theorem W18 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 18 ∧ Nat.Prime (x ^ 8 + (2 * 18 + 1 - x) ^ 8) :=
  ⟨10, by norm_num, by norm_num, by
    rw [show (10 : ℕ) ^ 8 + (2 * 18 + 1 - 10) ^ 8 = 282529536481 by norm_num]
    exact P282529536481⟩

theorem W19 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 19 ∧ Nat.Prime (x ^ 8 + (2 * 19 + 1 - x) ^ 8) :=
  ⟨10, by norm_num, by norm_num, by
    rw [show (10 : ℕ) ^ 8 + (2 * 19 + 1 - 10) ^ 8 = 500346412961 by norm_num]
    exact P500346412961⟩

theorem W20 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 20 ∧ Nat.Prime (x ^ 8 + (2 * 20 + 1 - x) ^ 8) :=
  ⟨17, by norm_num, by norm_num, by
    rw [show (17 : ℕ) ^ 8 + (2 * 20 + 1 - 17) ^ 8 = 117051071617 by norm_num]
    exact P117051071617⟩

theorem W21 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 21 ∧ Nat.Prime (x ^ 8 + (2 * 21 + 1 - x) ^ 8) :=
  ⟨6, by norm_num, by norm_num, by
    rw [show (6 : ℕ) ^ 8 + (2 * 21 + 1 - 6) ^ 8 = 3512481133537 by norm_num]
    exact P3512481133537⟩

theorem W22 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 22 ∧ Nat.Prime (x ^ 8 + (2 * 22 + 1 - x) ^ 8) :=
  ⟨11, by norm_num, by norm_num, by
    rw [show (11 : ℕ) ^ 8 + (2 * 22 + 1 - 11) ^ 8 = 1786008263777 by norm_num]
    exact P1786008263777⟩

theorem W23 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 23 ∧ Nat.Prime (x ^ 8 + (2 * 23 + 1 - x) ^ 8) :=
  ⟨7, by norm_num, by norm_num, by
    rw [show (7 : ℕ) ^ 8 + (2 * 23 + 1 - 7) ^ 8 = 6553605764801 by norm_num]
    exact P6553605764801⟩

theorem W24 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 24 ∧ Nat.Prime (x ^ 8 + (2 * 24 + 1 - x) ^ 8) :=
  ⟨5, by norm_num, by norm_num, by
    rw [show (5 : ℕ) ^ 8 + (2 * 24 + 1 - 5) ^ 8 = 14048224015841 by norm_num]
    exact P14048224015841⟩

theorem W25 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 25 ∧ Nat.Prime (x ^ 8 + (2 * 25 + 1 - x) ^ 8) :=
  ⟨10, by norm_num, by norm_num, by
    rw [show (10 : ℕ) ^ 8 + (2 * 25 + 1 - 10) ^ 8 = 7985025229121 by norm_num]
    exact P7985025229121⟩

theorem W26 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 26 ∧ Nat.Prime (x ^ 8 + (2 * 26 + 1 - x) ^ 8) :=
  ⟨5, by norm_num, by norm_num, by
    rw [show (5 : ℕ) ^ 8 + (2 * 26 + 1 - 5) ^ 8 = 28179280819681 by norm_num]
    exact P28179280819681⟩

theorem W28 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 28 ∧ Nat.Prime (x ^ 8 + (2 * 28 + 1 - x) ^ 8) :=
  ⟨2, by norm_num, by norm_num, by
    rw [show (2 : ℕ) ^ 8 + (2 * 28 + 1 - 2) ^ 8 = 83733937890881 by norm_num]
    exact P83733937890881⟩

theorem W29 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 29 ∧ Nat.Prime (x ^ 8 + (2 * 29 + 1 - x) ^ 8) :=
  ⟨11, by norm_num, by norm_num, by
    rw [show (11 : ℕ) ^ 8 + (2 * 29 + 1 - 11) ^ 8 = 28179494787937 by norm_num]
    exact P28179494787937⟩

theorem W30 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 30 ∧ Nat.Prime (x ^ 8 + (2 * 30 + 1 - x) ^ 8) :=
  ⟨3, by norm_num, by norm_num, by
    rw [show (3 : ℕ) ^ 8 + (2 * 30 + 1 - 3) ^ 8 = 128063081724577 by norm_num]
    exact P128063081724577⟩

theorem W31 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 31 ∧ Nat.Prime (x ^ 8 + (2 * 31 + 1 - x) ^ 8) :=
  ⟨4, by norm_num, by norm_num, by
    rw [show (4 : ℕ) ^ 8 + (2 * 31 + 1 - 4) ^ 8 = 146830437669857 by norm_num]
    exact P146830437669857⟩

theorem W32 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 32 ∧ Nat.Prime (x ^ 8 + (2 * 32 + 1 - x) ^ 8) :=
  ⟨7, by norm_num, by norm_num, by
    rw [show (7 : ℕ) ^ 8 + (2 * 32 + 1 - 7) ^ 8 = 128063087482817 by norm_num]
    exact P128063087482817⟩

theorem W33 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 33 ∧ Nat.Prime (x ^ 8 + (2 * 33 + 1 - x) ^ 8) :=
  ⟨6, by norm_num, by norm_num, by
    rw [show (6 : ℕ) ^ 8 + (2 * 33 + 1 - 6) ^ 8 = 191707314676897 by norm_num]
    exact P191707314676897⟩

theorem W34 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 34 ∧ Nat.Prime (x ^ 8 + (2 * 34 + 1 - x) ^ 8) :=
  ⟨11, by norm_num, by norm_num, by
    rw [show (11 : ℕ) ^ 8 + (2 * 34 + 1 - 11) ^ 8 = 128063296076897 by norm_num]
    exact P128063296076897⟩

theorem W35 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 35 ∧ Nat.Prime (x ^ 8 + (2 * 35 + 1 - x) ^ 8) :=
  ⟨2, by norm_num, by norm_num, by
    rw [show (2 : ℕ) ^ 8 + (2 * 35 + 1 - 2) ^ 8 = 513798374428897 by norm_num]
    exact P513798374428897⟩

theorem W38 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 38 ∧ Nat.Prime (x ^ 8 + (2 * 38 + 1 - x) ^ 8) :=
  ⟨6, by norm_num, by norm_num, by
    rw [show (6 : ℕ) ^ 8 + (2 * 38 + 1 - 6) ^ 8 = 645753532925377 by norm_num]
    exact P645753532925377⟩

theorem W39 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 39 ∧ Nat.Prime (x ^ 8 + (2 * 39 + 1 - x) ^ 8) :=
  ⟨2, by norm_num, by norm_num, by
    rw [show (2 : ℕ) ^ 8 + (2 * 39 + 1 - 2) ^ 8 = 1235736291547937 by norm_num]
    exact P1235736291547937⟩

theorem W40 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 40 ∧ Nat.Prime (x ^ 8 + (2 * 40 + 1 - x) ^ 8) :=
  ⟨17, by norm_num, by norm_num, by
    rw [show (17 : ℕ) ^ 8 + (2 * 40 + 1 - 17) ^ 8 = 281481952468097 by norm_num]
    exact P281481952468097⟩

theorem W41 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 41 ∧ Nat.Prime (x ^ 8 + (2 * 41 + 1 - x) ^ 8) :=
  ⟨12, by norm_num, by norm_num, by
    rw [show (12 : ℕ) ^ 8 + (2 * 41 + 1 - 12) ^ 8 = 645753961227457 by norm_num]
    exact P645753961227457⟩

theorem W42 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 42 ∧ Nat.Prime (x ^ 8 + (2 * 42 + 1 - x) ^ 8) :=
  ⟨6, by norm_num, by norm_num, by
    rw [show (6 : ℕ) ^ 8 + (2 * 42 + 1 - 6) ^ 8 = 1517108811586177 by norm_num]
    exact P1517108811586177⟩

theorem W43 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 43 ∧ Nat.Prime (x ^ 8 + (2 * 43 + 1 - x) ^ 8) :=
  ⟨4, by norm_num, by norm_num, by
    rw [show (4 : ℕ) ^ 8 + (2 * 43 + 1 - 4) ^ 8 = 2252292232204577 by norm_num]
    exact P2252292232204577⟩

theorem W44 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 44 ∧ Nat.Prime (x ^ 8 + (2 * 44 + 1 - x) ^ 8) :=
  ⟨2, by norm_num, by norm_num, by
    rw [show (2 : ℕ) ^ 8 + (2 * 44 + 1 - 2) ^ 8 = 3282116715437377 by norm_num]
    exact P3282116715437377⟩

theorem W45 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 45 ∧ Nat.Prime (x ^ 8 + (2 * 45 + 1 - x) ^ 8) :=
  ⟨3, by norm_num, by norm_num, by
    rw [show (3 : ℕ) ^ 8 + (2 * 45 + 1 - 3) ^ 8 = 3596345248061857 by norm_num]
    exact P3596345248061857⟩

theorem W46 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 46 ∧ Nat.Prime (x ^ 8 + (2 * 46 + 1 - x) ^ 8) :=
  ⟨8, by norm_num, by norm_num, by
    rw [show (8 : ℕ) ^ 8 + (2 * 46 + 1 - 8) ^ 8 = 2724905267167841 by norm_num]
    exact P2724905267167841⟩

theorem W47 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 47 ∧ Nat.Prime (x ^ 8 + (2 * 47 + 1 - x) ^ 8) :=
  ⟨8, by norm_num, by norm_num, by
    rw [show (8 : ℕ) ^ 8 + (2 * 47 + 1 - 8) ^ 8 = 3282116732214337 by norm_num]
    exact P3282116732214337⟩

theorem W48 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 48 ∧ Nat.Prime (x ^ 8 + (2 * 48 + 1 - x) ^ 8) :=
  ⟨5, by norm_num, by norm_num, by
    rw [show (5 : ℕ) ^ 8 + (2 * 48 + 1 - 5) ^ 8 = 5132188731766241 by norm_num]
    exact P5132188731766241⟩

theorem W49 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 49 ∧ Nat.Prime (x ^ 8 + (2 * 49 + 1 - x) ^ 8) :=
  ⟨13, by norm_num, by norm_num, by
    rw [show (13 : ℕ) ^ 8 + (2 * 49 + 1 - 13) ^ 8 = 2992180086796577 by norm_num]
    exact P2992180086796577⟩

theorem W50 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 50 ∧ Nat.Prime (x ^ 8 + (2 * 50 + 1 - x) ^ 8) :=
  ⟨11, by norm_num, by norm_num, by
    rw [show (11 : ℕ) ^ 8 + (2 * 50 + 1 - 11) ^ 8 = 4304672314358881 by norm_num]
    exact P4304672314358881⟩

theorem W51 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 51 ∧ Nat.Prime (x ^ 8 + (2 * 51 + 1 - x) ^ 8) :=
  ⟨7, by norm_num, by norm_num, by
    rw [show (7 : ℕ) ^ 8 + (2 * 51 + 1 - 7) ^ 8 = 7213895795603137 by norm_num]
    exact P7213895795603137⟩

theorem W53 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 53 ∧ Nat.Prime (x ^ 8 + (2 * 53 + 1 - x) ^ 8) :=
  ⟨4, by norm_num, by norm_num, by
    rw [show (4 : ℕ) ^ 8 + (2 * 53 + 1 - 4) ^ 8 = 12667700813941697 by norm_num]
    exact P12667700813941697⟩

theorem W54 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 54 ∧ Nat.Prime (x ^ 8 + (2 * 54 + 1 - x) ^ 8) :=
  ⟨12, by norm_num, by norm_num, by
    rw [show (12 : ℕ) ^ 8 + (2 * 54 + 1 - 12) ^ 8 = 7837434024358657 by norm_num]
    exact P7837434024358657⟩

theorem W55 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 55 ∧ Nat.Prime (x ^ 8 + (2 * 55 + 1 - x) ^ 8) :=
  ⟨8, by norm_num, by norm_num, by
    rw [show (8 : ℕ) ^ 8 + (2 * 55 + 1 - 8) ^ 8 = 12667700830653377 by norm_num]
    exact P12667700830653377⟩

theorem W56 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 56 ∧ Nat.Prime (x ^ 8 + (2 * 56 + 1 - x) ^ 8) :=
  ⟨9, by norm_num, by norm_num, by
    rw [show (9 : ℕ) ^ 8 + (2 * 56 + 1 - 9) ^ 8 = 13685690547099457 by norm_num]
    exact P13685690547099457⟩

theorem W57 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 57 ∧ Nat.Prime (x ^ 8 + (2 * 57 + 1 - x) ^ 8) :=
  ⟨6, by norm_num, by norm_num, by
    rw [show (6 : ℕ) ^ 8 + (2 * 57 + 1 - 6) ^ 8 = 19925626418581537 by norm_num]
    exact P19925626418581537⟩

theorem W58 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 58 ∧ Nat.Prime (x ^ 8 + (2 * 58 + 1 - x) ^ 8) :=
  ⟨5, by norm_num, by norm_num, by
    rw [show (5 : ℕ) ^ 8 + (2 * 58 + 1 - 5) ^ 8 = 24759631763338721 by norm_num]
    exact P24759631763338721⟩

theorem W59 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 59 ∧ Nat.Prime (x ^ 8 + (2 * 59 + 1 - x) ^ 8) :=
  ⟨1, by norm_num, by norm_num, by
    rw [show (1 : ℕ) ^ 8 + (2 * 59 + 1 - 1) ^ 8 = 37588592026706177 by norm_num]
    exact P37588592026706177⟩

theorem W60 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 60 ∧ Nat.Prime (x ^ 8 + (2 * 60 + 1 - x) ^ 8) :=
  ⟨4, by norm_num, by norm_num, by
    rw [show (4 : ℕ) ^ 8 + (2 * 60 + 1 - 4) ^ 8 = 35114532758081377 by norm_num]
    exact P35114532758081377⟩

theorem W61 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 61 ∧ Nat.Prime (x ^ 8 + (2 * 61 + 1 - x) ^ 8) :=
  ⟨11, by norm_num, by norm_num, by
    rw [show (11 : ℕ) ^ 8 + (2 * 61 + 1 - 11) ^ 8 = 24759631977306977 by norm_num]
    exact P24759631977306977⟩

theorem W62 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 62 ∧ Nat.Prime (x ^ 8 + (2 * 62 + 1 - x) ^ 8) :=
  ⟨3, by norm_num, by norm_num, by
    rw [show (3 : ℕ) ^ 8 + (2 * 62 + 1 - 3) ^ 8 = 49077072127310497 by norm_num]
    exact P49077072127310497⟩

theorem W63 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 63 ∧ Nat.Prime (x ^ 8 + (2 * 63 + 1 - x) ^ 8) :=
  ⟨5, by norm_num, by norm_num, by
    rw [show (5 : ℕ) ^ 8 + (2 * 63 + 1 - 5) ^ 8 = 49077072127694561 by norm_num]
    exact P49077072127694561⟩

theorem W64 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 64 ∧ Nat.Prime (x ^ 8 + (2 * 64 + 1 - x) ^ 8) :=
  ⟨20, by norm_num, by norm_num, by
    rw [show (20 : ℕ) ^ 8 + (2 * 64 + 1 - 20) ^ 8 = 19925652016901921 by norm_num]
    exact P19925652016901921⟩

theorem W65 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 65 ∧ Nat.Prime (x ^ 8 + (2 * 65 + 1 - x) ^ 8) :=
  ⟨6, by norm_num, by norm_num, by
    rw [show (6 : ℕ) ^ 8 + (2 * 65 + 1 - 6) ^ 8 = 59604644777070241 by norm_num]
    exact P59604644777070241⟩

theorem W66 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 66 ∧ Nat.Prime (x ^ 8 + (2 * 66 + 1 - x) ^ 8) :=
  ⟨1, by norm_num, by norm_num, by
    rw [show (1 : ℕ) ^ 8 + (2 * 66 + 1 - 1) ^ 8 = 92170395205042177 by norm_num]
    exact P92170395205042177⟩

theorem W67 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 67 ∧ Nat.Prime (x ^ 8 + (2 * 67 + 1 - x) ^ 8) :=
  ⟨28, by norm_num, by norm_num, by
    rw [show (28 : ℕ) ^ 8 + (2 * 67 + 1 - 28) ^ 8 = 17182239600317537 by norm_num]
    exact P17182239600317537⟩

theorem W68 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 68 ∧ Nat.Prime (x ^ 8 + (2 * 68 + 1 - x) ^ 8) :=
  ⟨6, by norm_num, by norm_num, by
    rw [show (6 : ℕ) ^ 8 + (2 * 68 + 1 - 6) ^ 8 = 86730203470685857 by norm_num]
    exact P86730203470685857⟩

theorem W69 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 69 ∧ Nat.Prime (x ^ 8 + (2 * 69 + 1 - x) ^ 8) :=
  ⟨2, by norm_num, by norm_num, by
    rw [show (2 : ℕ) ^ 8 + (2 * 69 + 1 - 2) ^ 8 = 124097929967680577 by norm_num]
    exact P124097929967680577⟩

theorem W70 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 70 ∧ Nat.Prime (x ^ 8 + (2 * 70 + 1 - x) ^ 8) :=
  ⟨1, by norm_num, by norm_num, by
    rw [show (1 : ℕ) ^ 8 + (2 * 70 + 1 - 1) ^ 8 = 147578905600000001 by norm_num]
    exact P147578905600000001⟩

theorem W71 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 71 ∧ Nat.Prime (x ^ 8 + (2 * 71 + 1 - x) ^ 8) :=
  ⟨17, by norm_num, by norm_num, by
    rw [show (17 : ℕ) ^ 8 + (2 * 71 + 1 - 17) ^ 8 = 63527886724242817 by norm_num]
    exact P63527886724242817⟩

theorem W72 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 72 ∧ Nat.Prime (x ^ 8 + (2 * 72 + 1 - x) ^ 8) :=
  ⟨3, by norm_num, by norm_num, by
    rw [show (3 : ℕ) ^ 8 + (2 * 72 + 1 - 3) ^ 8 = 165312903998921377 by norm_num]
    exact P165312903998921377⟩

theorem W73 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 73 ∧ Nat.Prime (x ^ 8 + (2 * 73 + 1 - x) ^ 8) :=
  ⟨2, by norm_num, by norm_num, by
    rw [show (2 : ℕ) ^ 8 + (2 * 73 + 1 - 2) ^ 8 = 195408755062890881 by norm_num]
    exact P195408755062890881⟩

theorem W74 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 74 ∧ Nat.Prime (x ^ 8 + (2 * 74 + 1 - x) ^ 8) :=
  ⟨15, by norm_num, by norm_num, by
    rw [show (15 : ℕ) ^ 8 + (2 * 74 + 1 - 15) ^ 8 = 103953328017390721 by norm_num]
    exact P103953328017390721⟩

theorem W75 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 75 ∧ Nat.Prime (x ^ 8 + (2 * 75 + 1 - x) ^ 8) :=
  ⟨16, by norm_num, by norm_num, by
    rw [show (16 : ℕ) ^ 8 + (2 * 75 + 1 - 16) ^ 8 = 110324041982857921 by norm_num]
    exact P110324041982857921⟩

theorem W76 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 76 ∧ Nat.Prime (x ^ 8 + (2 * 76 + 1 - x) ^ 8) :=
  ⟨1, by norm_num, by norm_num, by
    rw [show (1 : ℕ) ^ 8 + (2 * 76 + 1 - 1) ^ 8 = 284936905588473857 by norm_num]
    exact P284936905588473857⟩

theorem W77 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 77 ∧ Nat.Prime (x ^ 8 + (2 * 77 + 1 - x) ^ 8) :=
  ⟨7, by norm_num, by norm_num, by
    rw [show (7 : ℕ) ^ 8 + (2 * 77 + 1 - 7) ^ 8 = 230193853497931457 by norm_num]
    exact P230193853497931457⟩

theorem W78 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 78 ∧ Nat.Prime (x ^ 8 + (2 * 78 + 1 - x) ^ 8) :=
  ⟨2, by norm_num, by norm_num, by
    rw [show (2 : ℕ) ^ 8 + (2 * 78 + 1 - 2) ^ 8 = 333160561500390881 by norm_num]
    exact P333160561500390881⟩

theorem W79 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 79 ∧ Nat.Prime (x ^ 8 + (2 * 79 + 1 - x) ^ 8) :=
  ⟨68, by norm_num, by norm_num, by
    rw [show (68 : ℕ) ^ 8 + (2 * 79 + 1 - 68) ^ 8 = 5159688515804897 by norm_num]
    exact P5159688515804897⟩

theorem W80 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 80 ∧ Nat.Prime (x ^ 8 + (2 * 80 + 1 - x) ^ 8) :=
  ⟨17, by norm_num, by norm_num, by
    rw [show (17 : ℕ) ^ 8 + (2 * 80 + 1 - 17) ^ 8 = 184884265870793857 by norm_num]
    exact P184884265870793857⟩

theorem W81 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 81 ∧ Nat.Prime (x ^ 8 + (2 * 81 + 1 - x) ^ 8) :=
  ⟨5, by norm_num, by norm_num, by
    rw [show (5 : ℕ) ^ 8 + (2 * 81 + 1 - 5) ^ 8 = 388379855336470241 by norm_num]
    exact P388379855336470241⟩

theorem W82 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 82 ∧ Nat.Prime (x ^ 8 + (2 * 82 + 1 - x) ^ 8) :=
  ⟨23, by norm_num, by norm_num, by
    rw [show (23 : ℕ) ^ 8 + (2 * 82 + 1 - 23) ^ 8 = 165312982309900097 by norm_num]
    exact P165312982309900097⟩

theorem W83 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 83 ∧ Nat.Prime (x ^ 8 + (2 * 83 + 1 - x) ^ 8) :=
  ⟨14, by norm_num, by norm_num, by
    rw [show (14 : ℕ) ^ 8 + (2 * 83 + 1 - 14) ^ 8 = 300283485802190017 by norm_num]
    exact P300283485802190017⟩

theorem W84 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 84 ∧ Nat.Prime (x ^ 8 + (2 * 84 + 1 - x) ^ 8) :=
  ⟨22, by norm_num, by norm_num, by
    rw [show (22 : ℕ) ^ 8 + (2 * 84 + 1 - 22) ^ 8 = 218041312343025697 by norm_num]
    exact P218041312343025697⟩

theorem W85 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 85 ∧ Nat.Prime (x ^ 8 + (2 * 85 + 1 - x) ^ 8) :=
  ⟨7, by norm_num, by norm_num, by
    rw [show (7 : ℕ) ^ 8 + (2 * 85 + 1 - 7) ^ 8 = 523300059821438657 by norm_num]
    exact P523300059821438657⟩

theorem W86 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 86 ∧ Nat.Prime (x ^ 8 + (2 * 86 + 1 - x) ^ 8) :=
  ⟨20, by norm_num, by norm_num, by
    rw [show (20 : ℕ) ^ 8 + (2 * 86 + 1 - 20) ^ 8 = 300283509926400961 by norm_num]
    exact P300283509926400961⟩

theorem W87 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 87 ∧ Nat.Prime (x ^ 8 + (2 * 87 + 1 - x) ^ 8) :=
  ⟨34, by norm_num, by norm_num, by
    rw [show (34 : ℕ) ^ 8 + (2 * 87 + 1 - 34) ^ 8 = 156227637581718817 by norm_num]
    exact P156227637581718817⟩

theorem W88 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 88 ∧ Nat.Prime (x ^ 8 + (2 * 88 + 1 - x) ^ 8) :=
  ⟨7, by norm_num, by norm_num, by
    rw [show (7 : ℕ) ^ 8 + (2 * 88 + 1 - 7) ^ 8 = 697575744105764801 by norm_num]
    exact P697575744105764801⟩

theorem W89 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 89 ∧ Nat.Prime (x ^ 8 + (2 * 89 + 1 - x) ^ 8) :=
  ⟨6, by norm_num, by norm_num, by
    rw [show (6 : ℕ) ^ 8 + (2 * 89 + 1 - 6) ^ 8 = 802359178477771297 by norm_num]
    exact P802359178477771297⟩

theorem W90 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 90 ∧ Nat.Prime (x ^ 8 + (2 * 90 + 1 - x) ^ 8) :=
  ⟨5, by norm_num, by norm_num, by
    rw [show (5 : ℕ) ^ 8 + (2 * 90 + 1 - 5) ^ 8 = 920664383502546401 by norm_num]
    exact P920664383502546401⟩

theorem W91 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 91 ∧ Nat.Prime (x ^ 8 + (2 * 91 + 1 - x) ^ 8) :=
  ⟨20, by norm_num, by norm_num, by
    rw [show (20 : ℕ) ^ 8 + (2 * 91 + 1 - 20) ^ 8 = 498311439918121121 by norm_num]
    exact P498311439918121121⟩

theorem W92 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 92 ∧ Nat.Prime (x ^ 8 + (2 * 92 + 1 - x) ^ 8) :=
  ⟨3, by norm_num, by norm_num, by
    rw [show (3 : ℕ) ^ 8 + (2 * 92 + 1 - 3) ^ 8 = 1203846470694795937 by norm_num]
    exact P1203846470694795937⟩

theorem W93 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 93 ∧ Nat.Prime (x ^ 8 + (2 * 93 + 1 - x) ^ 8) :=
  ⟨6, by norm_num, by norm_num, by
    rw [show (6 : ℕ) ^ 8 + (2 * 93 + 1 - 6) ^ 8 = 1151936657825180257 by norm_num]
    exact P1151936657825180257⟩

theorem W94 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 94 ∧ Nat.Prime (x ^ 8 + (2 * 94 + 1 - x) ^ 8) :=
  ⟨17, by norm_num, by norm_num, by
    rw [show (17 : ℕ) ^ 8 + (2 * 94 + 1 - 17) ^ 8 = 765997900368616577 by norm_num]
    exact P765997900368616577⟩

theorem W95 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 95 ∧ Nat.Prime (x ^ 8 + (2 * 95 + 1 - x) ^ 8) :=
  ⟨2, by norm_num, by norm_num, by
    rw [show (2 : ℕ) ^ 8 + (2 * 95 + 1 - 2) ^ 8 = 1628150074335205537 by norm_num]
    exact P1628150074335205537⟩

theorem W96 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 96 ∧ Nat.Prime (x ^ 8 + (2 * 96 + 1 - x) ^ 8) :=
  ⟨20, by norm_num, by norm_num, by
    rw [show (20 : ℕ) ^ 8 + (2 * 96 + 1 - 20) ^ 8 = 802359204076091681 by norm_num]
    exact P802359204076091681⟩

theorem W97 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 97 ∧ Nat.Prime (x ^ 8 + (2 * 97 + 1 - x) ^ 8) :=
  ⟨16, by norm_num, by norm_num, by
    rw [show (16 : ℕ) ^ 8 + (2 * 97 + 1 - 16) ^ 8 = 1053960293183681057 by norm_num]
    exact P1053960293183681057⟩

theorem W98 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 98 ∧ Nat.Prime (x ^ 8 + (2 * 98 + 1 - x) ^ 8) :=
  ⟨9, by norm_num, by norm_num, by
    rw [show (9 : ℕ) ^ 8 + (2 * 98 + 1 - 9) ^ 8 = 1560496482708215617 by norm_num]
    exact P1560496482708215617⟩

theorem W99 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 99 ∧ Nat.Prime (x ^ 8 + (2 * 99 + 1 - x) ^ 8) :=
  ⟨4, by norm_num, by norm_num, by
    rw [show (4 : ℕ) ^ 8 + (2 * 99 + 1 - 4) ^ 8 = 2090628617375456161 by norm_num]
    exact P2090628617375456161⟩

theorem W100 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 100 ∧ Nat.Prime (x ^ 8 + (2 * 100 + 1 - x) ^ 8) :=
  ⟨35, by norm_num, by norm_num, by
    rw [show (35 : ℕ) ^ 8 + (2 * 100 + 1 - 35) ^ 8 = 576589063302985121 by norm_num]
    exact P576589063302985121⟩

end OMA.A218656P

theorem OMA.solution : OMA.R_OeisA218656_conjecture_3_R2.H1 := by
  intro n h1 h100 hex
  interval_cases n
  · exact OMA.A218656P.W1
  · exact OMA.A218656P.W2
  · exact absurd (by simp) hex
  · exact absurd (by simp) hex
  · exact OMA.A218656P.W5
  · exact OMA.A218656P.W6
  · exact OMA.A218656P.W7
  · exact OMA.A218656P.W8
  · exact OMA.A218656P.W9
  · exact OMA.A218656P.W10
  · exact OMA.A218656P.W11
  · exact OMA.A218656P.W12
  · exact OMA.A218656P.W13
  · exact OMA.A218656P.W14
  · exact OMA.A218656P.W15
  · exact OMA.A218656P.W16
  · exact OMA.A218656P.W17
  · exact OMA.A218656P.W18
  · exact OMA.A218656P.W19
  · exact OMA.A218656P.W20
  · exact OMA.A218656P.W21
  · exact OMA.A218656P.W22
  · exact OMA.A218656P.W23
  · exact OMA.A218656P.W24
  · exact OMA.A218656P.W25
  · exact OMA.A218656P.W26
  · exact absurd (by simp) hex
  · exact OMA.A218656P.W28
  · exact OMA.A218656P.W29
  · exact OMA.A218656P.W30
  · exact OMA.A218656P.W31
  · exact OMA.A218656P.W32
  · exact OMA.A218656P.W33
  · exact OMA.A218656P.W34
  · exact OMA.A218656P.W35
  · exact absurd (by simp) hex
  · exact absurd (by simp) hex
  · exact OMA.A218656P.W38
  · exact OMA.A218656P.W39
  · exact OMA.A218656P.W40
  · exact OMA.A218656P.W41
  · exact OMA.A218656P.W42
  · exact OMA.A218656P.W43
  · exact OMA.A218656P.W44
  · exact OMA.A218656P.W45
  · exact OMA.A218656P.W46
  · exact OMA.A218656P.W47
  · exact OMA.A218656P.W48
  · exact OMA.A218656P.W49
  · exact OMA.A218656P.W50
  · exact OMA.A218656P.W51
  · exact absurd (by simp) hex
  · exact OMA.A218656P.W53
  · exact OMA.A218656P.W54
  · exact OMA.A218656P.W55
  · exact OMA.A218656P.W56
  · exact OMA.A218656P.W57
  · exact OMA.A218656P.W58
  · exact OMA.A218656P.W59
  · exact OMA.A218656P.W60
  · exact OMA.A218656P.W61
  · exact OMA.A218656P.W62
  · exact OMA.A218656P.W63
  · exact OMA.A218656P.W64
  · exact OMA.A218656P.W65
  · exact OMA.A218656P.W66
  · exact OMA.A218656P.W67
  · exact OMA.A218656P.W68
  · exact OMA.A218656P.W69
  · exact OMA.A218656P.W70
  · exact OMA.A218656P.W71
  · exact OMA.A218656P.W72
  · exact OMA.A218656P.W73
  · exact OMA.A218656P.W74
  · exact OMA.A218656P.W75
  · exact OMA.A218656P.W76
  · exact OMA.A218656P.W77
  · exact OMA.A218656P.W78
  · exact OMA.A218656P.W79
  · exact OMA.A218656P.W80
  · exact OMA.A218656P.W81
  · exact OMA.A218656P.W82
  · exact OMA.A218656P.W83
  · exact OMA.A218656P.W84
  · exact OMA.A218656P.W85
  · exact OMA.A218656P.W86
  · exact OMA.A218656P.W87
  · exact OMA.A218656P.W88
  · exact OMA.A218656P.W89
  · exact OMA.A218656P.W90
  · exact OMA.A218656P.W91
  · exact OMA.A218656P.W92
  · exact OMA.A218656P.W93
  · exact OMA.A218656P.W94
  · exact OMA.A218656P.W95
  · exact OMA.A218656P.W96
  · exact OMA.A218656P.W97
  · exact OMA.A218656P.W98
  · exact OMA.A218656P.W99
  · exact OMA.A218656P.W100
