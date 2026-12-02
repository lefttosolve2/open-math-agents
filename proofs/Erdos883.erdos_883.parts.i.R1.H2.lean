import OMAReductions.R_Erdos883_erdos_883_parts_i_R1
import Mathlib

/-!
# Odd cycles in dense coprime graphs

We use the odd-vertex surplus and connector matching construction from Donald Della Pietra's
*Odd cycles at the sharp threshold in the coprime graph*.
https://github.com/donalddellapietra/erdos-883-proof/blob/main/odd-cycles-sharp-threshold-della-pietra.pdf

The interior odd vertices are ordered by totient ratio. A bound for the distribution of these
ratios comes from the divisibility patterns at $3,5,7,11,13$ and an estimate for the remaining primes.
-/

open Finset SimpleGraph Erdos883

namespace OMA.Erdos883Large

-- The cyclic embedding follows the reduction of @MrSeizy and @t1125-883.
private theorem cycle_of_order {A : Finset ℕ} {l : ℕ} (hl : 2 < l) (ho : Odd l)
    (f : Fin l → ℕ) (hinj : Function.Injective f) (hf : ∀ i, f i ∈ A)
    (hstep : ∀ i j : Fin l, (i.val + 1) % l = j.val → (f i).Coprime (f j)) :
    l ∈ (coprimeGraph.induce (A : Set ℕ)).oddCycleLengths := by
  let : NeZero l := ⟨by omega⟩
  have hone : (1 : Fin l).val = 1 := by
    change 1 % l = 1
    exact Nat.mod_eq_of_lt (by omega)
  have hforward (i j : Fin l) (h : (j - i).val = 1) : (f i).Coprime (f j) := by
    have he : j - i = 1 := Fin.ext (h.trans hone.symm)
    have he' := congrArg Fin.val (sub_eq_iff_eq_add.mp he)
    exact hstep i j (by simpa [Fin.val_add, hone, Nat.add_comm] using he'.symm)
  let φ : cycleGraph l →g coprimeGraph.induce (A : Set ℕ) :=
    { toFun := fun i => ⟨f i, hf i⟩
      map_rel' := by
        intro i j h
        change coprimeGraph.Adj (f i) (f j)
        rw [coprimeGraph, fromRel_adj]
        exact ⟨fun he => h.ne (hinj he),
          (cycleGraph_adj'.mp h).elim (fun h => Or.inr (hforward j i h))
            (fun h => Or.inl (hforward i j h))⟩ }
  exact ⟨(cycleGraph_isContained_iff hl).mp
    ⟨⟨φ, fun i j he => hinj (congrArg Subtype.val he)⟩⟩, ho⟩

private theorem cycle_of_connectors {A : Finset ℕ} {k : ℕ} (hk : 0 < k)
    (o : Fin (k + 1) → ℕ) (c : Fin k → ℕ)
    (hoi : Function.Injective o) (hci : Function.Injective c)
    (ho : ∀ i, o i ∈ A) (hc : ∀ i, c i ∈ A)
    (hdisj : ∀ i j, o i ≠ c j)
    (hends : (o (Fin.last k)).Coprime (o 0))
    (hgap : ∀ i : Fin k, (o i.castSucc).Coprime (c i) ∧ (c i).Coprime (o i.succ)) :
    2 * k + 1 ∈ (coprimeGraph.induce (A : Set ℕ)).oddCycleLengths := by
  let f (i : Fin (2 * k + 1)) : ℕ :=
    if h : i.val % 2 = 0 then o ⟨i.val / 2, by omega⟩ else c ⟨i.val / 2, by omega⟩
  apply cycle_of_order (by omega) ⟨k, rfl⟩ f
  · intro i j e
    unfold f at e
    apply Fin.ext
    split_ifs at e with hi hj hj
    · have h := congrArg Fin.val (hoi e)
      change i.val / 2 = j.val / 2 at h
      omega
    · exact (hdisj _ _ e).elim
    · exact (hdisj _ _ e.symm).elim
    · have h := congrArg Fin.val (hci e)
      change i.val / 2 = j.val / 2 at h
      omega
  · intro i
    unfold f
    split_ifs
    · exact ho _
    · exact hc _
  · intro i j h
    have hi := i.isLt
    have hj := j.isLt
    by_cases hlast : i.val = 2 * k
    · have hj0 : j.val = 0 := by
        rw [hlast, Nat.mod_self] at h
        exact h.symm
      have he : i.val % 2 = 0 := by omega
      have he' : j.val % 2 = 0 := by omega
      simpa only [f, dif_pos he, dif_pos he',
        show (⟨i.val / 2, by omega⟩ : Fin (k + 1)) = Fin.last k by apply Fin.ext; simp; omega,
        show (⟨j.val / 2, by omega⟩ : Fin (k + 1)) = 0 by apply Fin.ext; simp; omega] using hends
    · have hn : j.val = i.val + 1 := by
        have hit : i.val + 1 < 2 * k + 1 := by omega
        rw [Nat.mod_eq_of_lt hit] at h
        exact h.symm
      by_cases he : i.val % 2 = 0
      · have he' : j.val % 2 ≠ 0 := by omega
        have e : (⟨i.val / 2, by omega⟩ : Fin (k + 1)) =
            (⟨j.val / 2, by omega⟩ : Fin k).castSucc := by apply Fin.ext; simp; omega
        simpa only [f, dif_pos he, dif_neg he', e] using (hgap ⟨j.val / 2, by omega⟩).1
      · have he' : j.val % 2 = 0 := by omega
        have e : (⟨j.val / 2, by omega⟩ : Fin (k + 1)) =
            (⟨i.val / 2, by omega⟩ : Fin k).succ := by apply Fin.ext; simp; omega
        simpa only [f, dif_neg he, dif_pos he', e] using (hgap ⟨i.val / 2, by omega⟩).2

private theorem ordered_hall {k : ℕ} (D : Fin k → Finset ℕ)
    (h : ∀ j, 0 < j → j ≤ k → ((univ : Finset (Fin k)).filter (fun i => (D i).card < j)).card < j) :
    ∃ c : Fin k → ℕ, Function.Injective c ∧ ∀ i, c i ∈ D i := by
  apply (all_card_le_biUnion_card_iff_existsInjective' D).mp
  intro s
  by_contra! hsmall
  have hsub : s ⊆ univ.filter (fun i => (D i).card < s.card) := by
    intro i hi
    refine mem_filter.mpr ⟨mem_univ _, lt_of_le_of_lt (card_le_card ?_) hsmall⟩
    intro x hx
    exact mem_biUnion.mpr ⟨i, hi, hx⟩
  have hcard := card_le_card hsub
  exact (h _ (by omega) (by simpa using card_le_univ s)).not_ge hcard

private abbrev interval (n : ℕ) := Ioc 0 n

private def sift (oddOnly : Bool) (P : Finset ℕ) (n : ℕ) : Finset ℕ :=
  (interval n).filter fun x => (oddOnly = true → ¬ 2 ∣ x) ∧ ∀ p ∈ P, ¬ p ∣ x

private def ratio (P : Finset ℕ) : ℚ := ∏ p ∈ P, (1 - 1 / (p : ℚ))

private theorem ratio_nonneg {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p) :
    0 ≤ ratio P := by
  apply prod_nonneg
  intro p hp
  have hp' : (1 : ℚ) ≤ p := by exact_mod_cast (hP p hp).one_lt.le
  exact sub_nonneg.mpr (div_le_one (by positivity) |>.mpr hp')

private theorem ratio_le_one {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p) :
    ratio P ≤ 1 := by
  apply prod_le_one
  · intro p hp
    have hp' : (1 : ℚ) ≤ p := by exact_mod_cast (hP p hp).one_lt.le
    exact sub_nonneg.mpr (div_le_one (by positivity) |>.mpr hp')
  · intro p hp
    simp only [sub_le_self_iff]
    positivity

private theorem sift_mul_card (oddOnly : Bool) {P : Finset ℕ} {d n : ℕ}
    (hd : 0 < d) (ho : oddOnly = true → ¬ 2 ∣ d)
    (hP : ∀ p ∈ P, Nat.Prime p ∧ ¬ p ∣ d) :
    ((sift oddOnly P n).filter (d ∣ ·)).card = (sift oddOnly P (n / d)).card := by
  symm
  apply card_nbij (fun x => d * x)
  · intro x hx
    simp only [Finset.mem_coe, sift, mem_filter, mem_Ioc] at hx ⊢
    exact ⟨⟨⟨Nat.mul_pos hd hx.1.1, by
      rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd).mp hx.1.2⟩,
      fun h hh => ((Nat.prime_two.dvd_mul.mp hh).resolve_left (ho h)) |> hx.2.1 h,
      fun p hp hh => hx.2.2 p hp (((hP p hp).1.dvd_mul.mp hh).resolve_left (hP p hp).2)⟩,
      dvd_mul_right _ _⟩
  · intro x _ y _ h
    exact Nat.eq_of_mul_eq_mul_left hd h
  · intro y hy
    simp only [Finset.mem_coe, sift, mem_filter, mem_Ioc] at hy
    obtain ⟨x, rfl⟩ := hy.2
    refine ⟨x, ?_, rfl⟩
    simp only [Finset.mem_coe, sift, mem_filter, mem_Ioc]
    exact ⟨⟨by
        by_contra! h
        have e : x = 0 := by omega
        simpa [e] using hy.1.1.1,
      (Nat.le_div_iff_mul_le hd).mpr (by simpa [mul_comm] using hy.1.1.2)⟩,
      fun h hh => hy.1.2.1 h (dvd_mul_of_dvd_right hh _),
      fun p hp hh => hy.1.2.2 p hp (dvd_mul_of_dvd_right hh _)⟩

private theorem sift_split (oddOnly : Bool) {P : Finset ℕ} {p n : ℕ}
    (hp : Nat.Prime p) (hno : p ∉ P) (ho : oddOnly = true → ¬ 2 ∣ p)
    (hP : ∀ q ∈ P, Nat.Prime q) :
    (sift oddOnly (insert p P) n).card + (sift oddOnly P (n / p)).card =
      (sift oddOnly P n).card := by
  have he : sift oddOnly (insert p P) n = (sift oddOnly P n).filter (¬ p ∣ ·) := by
    ext x
    simp only [sift, mem_filter, forall_mem_insert]
    tauto
  rw [he, ← sift_mul_card oddOnly hp.pos ho]
  · simpa [Nat.add_comm] using
      (card_filter_add_card_filter_not (s := sift oddOnly P n) (p ∣ ·))
  · intro q hq
    have hqp : q ≠ p := fun h => hno (h ▸ hq)
    exact ⟨hP q hq, fun hd => hqp ((Nat.prime_dvd_prime_iff_eq (hP q hq) hp).mp hd)⟩

private def parityDensity (oddOnly : Bool) : ℚ := if oddOnly then 1 / 2 else 1

/-- Excluding a new prime subtracts the sifted count in the interval scaled by that prime. -/
private theorem sift_estimate (oddOnly : Bool) (P : Finset ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p ∧ (oddOnly = true → ¬ 2 ∣ p))
    (n : ℕ) (x : ℚ) (hlo : (n : ℚ) ≤ x) (hhi : x < (n : ℚ) + 1) :
    x * parityDensity oddOnly * ratio P - (2 : ℚ) ^ P.card ≤ (sift oddOnly P n).card ∧
      (sift oddOnly P n).card ≤ x * parityDensity oddOnly * ratio P + (2 : ℚ) ^ P.card := by
  induction P using Finset.induction_on generalizing n x with
  | empty =>
    cases oddOnly
    · simp [parityDensity, ratio, sift, Nat.card_Ioc]
      constructor <;> linarith
    · have hsplit := card_filter_add_card_filter_not (s := interval n) (2 ∣ ·)
      rw [Nat.Ioc_filter_dvd_card_eq_div, Nat.card_Ioc, Nat.sub_zero] at hsplit
      have hs : (sift true ∅ n).card = n - n / 2 := by
        simpa [sift] using (show _ = _ by omega : ((interval n).filter (¬ 2 ∣ ·)).card = n - n / 2)
      have hn : n ≤ 2 * (n - n / 2) ∧ 2 * (n - n / 2) ≤ n + 1 := by omega
      have h₁ : (n : ℚ) ≤ 2 * ((n - n / 2 : ℕ) : ℚ) := by exact_mod_cast hn.1
      have h₂ : (2 : ℚ) * ((n - n / 2 : ℕ) : ℚ) ≤ (n : ℚ) + 1 := by exact_mod_cast hn.2
      rw [hs]
      simp only [parityDensity, if_true, ratio, prod_empty, card_empty, pow_zero, mul_one]
      constructor <;> linarith
  | @insert p P hpP ih =>
    have hp := hP p (mem_insert_self _ _)
    have hrest := fun q hq => hP q (mem_insert_of_mem hq)
    have hdp : (0 : ℚ) < p := by exact_mod_cast hp.1.pos
    have hleft : ((n / p : ℕ) : ℚ) ≤ x / p := by
      apply (le_div_iff₀ hdp).mpr
      exact le_trans (by exact_mod_cast Nat.div_mul_le_self n p) hlo
    have hright : x / p < ((n / p : ℕ) : ℚ) + 1 := by
      apply (div_lt_iff₀ hdp).mpr
      have h₁ : n + 1 ≤ (n / p + 1) * p := by
        have hh := Nat.mod_lt n hp.1.pos
        have he := Nat.mod_add_div n p
        rw [add_mul, one_mul, mul_comm (n / p)]
        omega
      exact hhi.trans_le (by exact_mod_cast h₁)
    have hsplit : ((sift oddOnly (insert p P) n).card : ℚ) +
        ((sift oddOnly P (n / p)).card : ℚ) = (sift oddOnly P n).card := by
      exact_mod_cast sift_split oddOnly (n := n) hp.1 hpP hp.2 (fun q hq => (hrest q hq).1)
    obtain ⟨ha, hb⟩ := ih hrest n x hlo hhi
    obtain ⟨hc, hd⟩ := ih hrest (n / p) (x / p) hleft hright
    have he : x * parityDensity oddOnly * ratio (insert p P) =
        x * parityDensity oddOnly * ratio P - (x / p) * parityDensity oddOnly * ratio P := by
      rw [ratio, prod_insert hpP, ← ratio]
      ring
    rw [he, card_insert_of_notMem hpP, pow_succ]
    constructor <;> linarith

private theorem scaled_prod (P S : Finset ℕ) (f : ℕ → ℚ) {c : ℚ} (hc : 0 < c)
    (hf : ∀ p ∈ P, 0 ≤ f p) (hS : ∀ p ∈ S, c ≤ f p)
    (hrest : ∀ p ∈ P, p ∉ S → f p ≤ c) :
    ∏ p ∈ P, f p ≤ c ^ P.card * ∏ p ∈ S, f p / c := by
  calc
    ∏ p ∈ P, f p ≤ ∏ p ∈ P, c * (if p ∈ S then f p / c else 1) := by
      apply prod_le_prod hf
      intro p hp
      by_cases hs : p ∈ S
      · rw [if_pos hs]
        field_simp
        rfl
      · simpa [hs] using hrest p hp hs
    _ = c ^ P.card * ∏ p ∈ P.filter (· ∈ S), f p / c := by
      rw [prod_mul_distrib, prod_const, prod_filter]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hc.le _)
      exact prod_le_prod_of_subset_of_one_le (fun p hp => (mem_filter.mp hp).2)
        (fun p hp => div_nonneg (le_trans hc.le (hS p (mem_filter.mp hp).2)) hc.le)
        (fun p hp _ => (one_le_div hc).mpr (hS p hp))

private def tenPrimes : Finset ℕ := {3,5,7,11,13,17,19,23,29,31}
private def factorError (p : ℕ) : ℚ := 2 * p / ((p : ℚ) - 1)
private def factorSquare (p : ℕ) : ℚ := 4 * p / ((p : ℚ) - 1)^2

/-- The factorisation of a product of two odd vertices bounds the sifting error. -/
private theorem sieve_error {P : Finset ℕ} {n : ℕ} (hn : 200000 ≤ n)
    (hP : ∀ p ∈ P, Nat.Prime p ∧ ¬ 2 ∣ p) (hprod : (∏ p ∈ P, p) ≤ n * n) :
    (2 : ℚ) ^ P.card ≤ (n : ℚ) / 90 * ratio P := by
  have hpgt (p : ℕ) (hp : p ∈ P) : (1 : ℚ) < p := by
    exact_mod_cast (hP p hp).1.one_lt
  have hnon (p : ℕ) (hp : p ∈ P) : 0 ≤ factorError p := by
    unfold factorError
    exact div_nonneg (by positivity) (sub_nonneg.mpr (hpgt p hp).le)
  have h35 (p : ℕ) (hp : p ∈ P) (hs : p ∉ tenPrimes) : 35 ≤ p := by
    by_contra! h
    have ht : ∀ p : Fin 35, Nat.Prime p.val → ¬ 2 ∣ p.val → p.val ∈ tenPrimes := by decide +kernel
    exact hs (ht ⟨p,h⟩ (hP p hp).1 (hP p hp).2)
  have hF : ∏ p ∈ P, factorError p ≤ (n : ℚ) / 90 := by
    by_cases hcard : P.card ≤ 9
    · have hcap := scaled_prod P tenPrimes factorError (c := 31/15) (by norm_num) hnon
        (by
          intro p hp
          simp only [tenPrimes, mem_insert, mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            norm_num [factorError])
        (by
          intro p hp hs
          have hh : (35 : ℚ) ≤ p := by exact_mod_cast h35 p hp hs
          apply (div_le_iff₀ (sub_pos.mpr (hpgt p hp))).mpr
          linarith)
      have hn' : (200000 : ℚ) ≤ n := by exact_mod_cast hn
      calc
        _ ≤ _ := hcap
        _ ≤ (31/15 : ℚ)^9 * ∏ p ∈ tenPrimes, factorError p / (31/15) := by
          gcongr
          · apply prod_nonneg
            intro p hp
            simp only [tenPrimes, mem_insert, mem_singleton] at hp
            rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              norm_num [factorError]
          · norm_num
        _ ≤ (200000 : ℚ) / 90 := by decide +kernel
        _ ≤ _ := by linarith
    · have hcap := scaled_prod P tenPrimes factorSquare (c := 1/8) (by norm_num)
        (fun p hp => by unfold factorSquare; positivity)
        (by
          intro p hp
          simp only [tenPrimes, mem_insert, mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            norm_num [factorSquare])
        (by
          intro p hp hs
          have hh : (35 : ℚ) ≤ p := by exact_mod_cast h35 p hp hs
          apply (div_le_iff₀ (sq_pos_of_pos (sub_pos.mpr (hpgt p hp)))).mpr
          nlinarith [sq_nonneg ((p : ℚ) - 35)])
      have hcap' : ∏ p ∈ P, factorSquare p ≤ (1/90 : ℚ)^2 := by
        calc
          _ ≤ _ := hcap
          _ ≤ (1/8 : ℚ)^10 * ∏ p ∈ tenPrimes, factorSquare p / (1/8) := by
            apply mul_le_mul_of_nonneg_right
            · exact pow_le_pow_of_le_one (a := (1/8 : ℚ)) (by norm_num) (by norm_num) (by omega)
            · apply prod_nonneg
              intro p hp
              unfold factorSquare
              positivity
          _ ≤ _ := by decide +kernel
      have he : (∏ p ∈ P, factorError p)^2 = (∏ p ∈ P, factorSquare p) * ∏ p ∈ P, (p : ℚ) := by
        rw [← prod_pow, ← prod_mul_distrib]
        refine prod_congr rfl fun p hp => ?_
        unfold factorSquare factorError
        have hnz : (p : ℚ) - 1 ≠ 0 := (sub_pos.mpr (hpgt p hp)).ne'
        field_simp
        ring
      have hp' : (∏ p ∈ P, (p : ℚ)) ≤ (n : ℚ) * n := by
        rw [← Nat.cast_prod, ← Nat.cast_mul]
        exact_mod_cast hprod
      have he' : (∏ p ∈ P, factorError p)^2 ≤ ((n : ℚ) / 90)^2 := by
        rw [he]
        calc
          _ ≤ (1/90 : ℚ)^2 * ((n : ℚ) * n) :=
            mul_le_mul hcap' hp' (by positivity) (by norm_num)
          _ = _ := by ring
      exact le_of_sq_le_sq he' (by positivity)
  have hidentity : (∏ p ∈ P, factorError p) * ratio P = (2 : ℚ)^P.card := by
    rw [ratio, ← prod_mul_distrib, ← prod_const]
    refine prod_congr rfl fun p hp => ?_
    unfold factorError
    have hp0 : (p : ℚ) ≠ 0 := by linarith [hpgt p hp]
    have hp1 : (p : ℚ) - 1 ≠ 0 := (sub_pos.mpr (hpgt p hp)).ne'
    field_simp
  rw [← hidentity]
  exact mul_le_mul_of_nonneg_right hF (ratio_nonneg fun p hp => (hP p hp).1)

private def profile (u : ℕ) : ℚ := ratio u.primeFactors

private theorem profile_nonneg (u : ℕ) : 0 ≤ profile u :=
  ratio_nonneg fun _ => Nat.prime_of_mem_primeFactors

private theorem profile_mul {u v : ℕ} (hu : 0 < u) (hv : 0 < v) :
    profile u * profile v ≤ profile (u*v) := by
  have he {t : ℕ} (ht : 0 < t) : profile t = (t.totient : ℚ) / t := by
    have ht' : (0 : ℚ) < t := by exact_mod_cast ht
    rw [Nat.totient_eq_mul_prod_factors, mul_comm, mul_div_cancel_right₀ _ ht'.ne']
    simp [profile, ratio, one_div]
  rw [he hu, he hv, he (Nat.mul_pos hu hv), div_mul_div_comm, Nat.cast_mul]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Nat.totient_super_multiplicative u v

private theorem coprime_count {n u v N : ℕ} (hn : 200000 ≤ n)
    (hu : u ∈ interval n) (hv : v ∈ interval n) (huo : ¬ 2 ∣ u) (hvo : ¬ 2 ∣ v) :
    ((N : ℚ) - n / 90) * (profile u * profile v) ≤
      (((interval N).filter fun z => (u*v).Coprime z).card : ℚ) := by
  by_cases hN : (n : ℚ) / 90 ≤ N
  · obtain ⟨hu₀, hu₁⟩ := mem_Ioc.mp hu
    obtain ⟨hv₀, hv₁⟩ := mem_Ioc.mp hv
    let P := (u*v).primeFactors
    have hP (p : ℕ) (hp : p ∈ P) : Nat.Prime p ∧ ¬ 2 ∣ p := by
      obtain ⟨hprime, hd, _⟩ := Nat.mem_primeFactors.mp hp
      refine ⟨hprime, fun h => ?_⟩
      exact (Nat.prime_two.dvd_mul.mp (h.trans hd)).elim huo hvo
    have hprod : ∏ p ∈ P, p ≤ n * n :=
      (Nat.le_of_dvd (Nat.mul_pos hu₀ hv₀) (Nat.prod_primeFactors_dvd _)).trans (Nat.mul_le_mul hu₁ hv₁)
    have hset : (interval N).filter (fun z => (u*v).Coprime z) = sift false P N := by
      ext z
      simp only [sift, mem_filter, Bool.false_eq_true, false_implies, true_and, and_congr_right_iff]
      intro _
      constructor
      · intro hc p hp hpz
        exact (hP p hp).1.not_dvd_one (hc ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) hpz)
      · intro h
        by_contra hc
        obtain ⟨p, hp, hp₁, hp₂⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
        exact h p (Nat.mem_primeFactors.mpr ⟨hp, hp₁, (Nat.mul_pos hu₀ hv₀).ne'⟩) hp₂
    rw [hset]
    have h := (sift_estimate false P (fun p hp => ⟨(hP p hp).1, by simp⟩) N N le_rfl (by linarith)).1
    have he := sieve_error hn hP hprod
    simp only [parityDensity, Bool.false_eq_true, if_false, mul_one] at h
    calc
      _ ≤ ((N : ℚ) - n/90) * profile (u*v) :=
        mul_le_mul_of_nonneg_left (profile_mul hu₀ hv₀) (sub_nonneg.mpr hN)
      _ ≤ _ := by change _ * ratio P ≤ _; linarith
  · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_ge hN))
      (mul_nonneg (profile_nonneg u) (profile_nonneg v))).trans (by positivity)

private abbrev oddRange (n : ℕ) := sift true ∅ n

private theorem mem_oddRange {n x : ℕ} : x ∈ oddRange n ↔ x ∈ interval n ∧ ¬ 2 ∣ x := by
  simp [sift]

private theorem ratio_pos {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p) : 0 < ratio P := by
  apply prod_pos
  intro p hp
  have h : (1 : ℚ) < p := by exact_mod_cast (hP p hp).one_lt
  exact sub_pos.mpr ((div_lt_one (by positivity)).mpr h)

private theorem ratio_lower {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p) :
    1 - ∑ p ∈ P, (p : ℚ)⁻¹ ≤ ratio P := by
  induction P using Finset.induction_on with
  | empty => simp [ratio]
  | @insert p P hpin ih =>
    have hp := hP p (mem_insert_self _ _)
    have hP' : ∀ q ∈ P, Nat.Prime q := fun q hq => hP q (mem_insert_of_mem hq)
    have hz : (0 : ℚ) ≤ (p : ℚ)⁻¹ := by positivity
    have hb := mul_le_mul_of_nonneg_left (ratio_le_one hP') hz
    rw [sum_insert hpin, ratio, prod_insert hpin, ← ratio, one_div]
    linarith [ih hP']

private theorem odd_inv_sq {k n : ℕ} (hk : k ≠ 0) (P : Finset ℕ)
    (hP : ∀ p ∈ P, k < p/2 ∧ p%2 = 1 ∧ p ≤ n) :
    ∑ p ∈ P, ((p : ℚ)^2)⁻¹ ≤ 1 / (4 * (k : ℚ)) := by
  let f (p : ℕ) := p/2
  have hi : Set.InjOn f (P : Set ℕ) := by
    intro p hp q hq h
    have hp' := (hP p hp).2.1
    have hq' := (hP q hq).2.1
    change p/2 = q/2 at h
    omega
  calc
    _ ≤ ∑ p ∈ P, (1/4 : ℚ) * (((f p : ℕ) : ℚ)^2)⁻¹ := by
      apply sum_le_sum
      intro p hp
      have hh : (2 : ℚ) * (f p : ℚ) ≤ p := by
        exact_mod_cast (show 2 * f p ≤ p by dsimp [f]; omega)
      have hn : (0 : ℚ) ≤ 2 * (f p : ℚ) := by positivity
      have hs := pow_le_pow_left₀ hn hh 2
      have hc : (0 : ℚ) < (f p : ℚ) := by
        exact_mod_cast (show 0 < f p by have := (hP p hp).1; dsimp [f]; omega)
      calc
        _ ≤ ((2 * (f p : ℚ))^2)⁻¹ := inv_anti₀ (by positivity) hs
        _ = _ := by rw [mul_pow, mul_inv]; norm_num
    _ = (1/4 : ℚ) * ∑ p ∈ P.image f, ((p : ℚ)^2)⁻¹ := by
      rw [mul_sum, sum_image hi]
    _ ≤ (1/4 : ℚ) * ∑ p ∈ Ioc k (max n k), ((p : ℚ)^2)⁻¹ := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply sum_le_sum_of_subset_of_nonneg _ (by intros; positivity)
      intro q hq
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
      exact mem_Ioc.mpr ⟨(hP p hp).1, by have := (hP p hp).2.2; dsimp [f]; omega⟩
    _ ≤ _ := by
      have h := sum_Ioc_inv_sq_le_sub (α := ℚ) hk (le_max_right n k)
      have h' : (0 : ℚ) ≤ ((max n k : ℕ) : ℚ)⁻¹ := by positivity
      rw [show (1 : ℚ) / (4 * (k : ℚ)) = 4⁻¹ * (k : ℚ)⁻¹ by simp [one_div, mul_comm]]
      linarith

private def headPrimes : Finset ℕ := {3,5,7,11,13}

private theorem head_prime {p : ℕ} (hp : p ∈ headPrimes) : Nat.Prime p ∧ ¬ 2 ∣ p ∧ p ≤ 13 := by
  simp only [headPrimes, mem_insert, mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem head_contains {p : ℕ} (hp : Nat.Prime p) (ho : ¬ 2 ∣ p) (h : p ≤ 13) :
    p ∈ headPrimes := by
  have hh : ∀ q : Fin 14, Nat.Prime q.val → ¬ 2 ∣ q.val → q.val ∈ headPrimes := by decide
  exact hh ⟨p, by omega⟩ hp ho

-- Each pattern has its own density and its own bound for the sum over larger prime factors.
private def signature (u : ℕ) := headPrimes.filter (· ∣ u)
private def fiber (n : ℕ) (s : Finset ℕ) := (oddRange n).filter (fun u => signature u = s)
private def primeProd (s : Finset ℕ) : ℕ := ∏ p ∈ s, p
private def signatureDensity (s : Finset ℕ) : ℚ := ratio (headPrimes \ s) / (2 * (primeProd s : ℚ))
private def signatureError (s : Finset ℕ) : ℚ := (2 : ℚ) ^ (headPrimes \ s).card
private def signatureMass (s : Finset ℕ) : ℚ := signatureDensity s + signatureError s / 200000
private def tailMass (s : Finset ℕ) : ℚ :=
  signatureDensity s * (33/2000) + signatureError s * (43/50) / 200000 + 1 / (1996 * (primeProd s : ℚ))

private theorem signature_eq {u : ℕ} (hu : 0 < u) : signature u = u.primeFactors ∩ headPrimes := by
  ext p
  simp only [signature, mem_filter, mem_inter, Nat.mem_primeFactors]
  constructor
  · rintro ⟨hp, hd⟩
    exact ⟨⟨(head_prime hp).1, hd, hu.ne'⟩, hp⟩
  · rintro ⟨⟨_,hd,_⟩,hp⟩
    exact ⟨hp,hd⟩

private theorem primeProd_pos {s : Finset ℕ} (hs : s ⊆ headPrimes) : 0 < primeProd s :=
  prod_pos fun _ hp => (head_prime (hs hp)).1.pos

private theorem primeProd_not_dvd {p : ℕ} {s : Finset ℕ} (hp : Nat.Prime p)
    (hs : s ⊆ headPrimes) (h : p ∉ s) : ¬ p ∣ primeProd s := by
  intro hd
  obtain ⟨q,hq,hpq⟩ := (hp.prime.dvd_finsetProd_iff id).mp hd
  exact h ((Nat.prime_dvd_prime_iff_eq hp (head_prime (hs hq)).1).mp hpq ▸ hq)

private theorem fiber_eq {n : ℕ} {s : Finset ℕ} (hs : s ⊆ headPrimes) :
    fiber n s = (sift true (headPrimes \ s) n).filter (primeProd s ∣ ·) := by
  ext x
  have hm (P : Finset ℕ) :
      x ∈ sift true P n ↔ x ∈ interval n ∧ ¬ 2 ∣ x ∧ ∀ p ∈ P, ¬ p ∣ x := by
    simp [sift]
  simp only [fiber, mem_filter]
  rw [mem_oddRange, hm]
  constructor
  · rintro ⟨⟨hx, hx2⟩, hsig⟩
    refine ⟨⟨hx, hx2, ?_⟩, ?_⟩
    · intro p hp hd
      have hh : p ∈ signature x := mem_filter.mpr ⟨(mem_sdiff.mp hp).1, hd⟩
      rw [hsig] at hh
      exact (mem_sdiff.mp hp).2 hh
    · rw [← hsig, signature_eq (mem_Ioc.mp hx).1]
      exact (prod_dvd_prod_of_subset _ _ id inter_subset_left).trans (Nat.prod_primeFactors_dvd x)
  · rintro ⟨⟨hx, hx2, he⟩, hd⟩
    refine ⟨⟨hx,hx2⟩, ?_⟩
    ext p
    simp only [signature, mem_filter]
    constructor
    · rintro ⟨hp,hpx⟩
      by_contra h
      exact he p (mem_sdiff.mpr ⟨hp,h⟩) hpx
    · intro hp
      exact ⟨hs hp, (dvd_prod_of_mem id hp).trans hd⟩

private theorem fiber_mul {n p : ℕ} {s : Finset ℕ} (hs : s ⊆ headPrimes)
    (hp : Nat.Prime p) (h13 : 13 < p) :
    (fiber n s).filter (p ∣ ·) = (sift true (headPrimes \ s) n).filter (primeProd s * p ∣ ·) := by
  have hpd : ¬ p ∣ primeProd s := primeProd_not_dvd hp hs (fun h => h13.not_ge (head_prime (hs h)).2.2)
  have hc := (hp.coprime_iff_not_dvd.mpr hpd).symm
  rw [fiber_eq hs]
  ext x
  simp only [mem_filter, and_assoc, and_congr_right_iff]
  intro _
  exact ⟨fun h => hc.mul_dvd_of_dvd_of_dvd h.1 h.2,
    fun h => ⟨(dvd_mul_right _ _).trans h, (dvd_mul_left _ _).trans h⟩⟩

private theorem fiber_scaled_bound {n a : ℕ} {s : Finset ℕ} (hs : s ⊆ headPrimes)
    (ha : 0 < a) (ha2 : ¬ 2 ∣ a)
    (hpa : ∀ p ∈ headPrimes \ s, ¬ p ∣ a) :
    (((sift true (headPrimes \ s) n).filter (primeProd s * a ∣ ·)).card : ℚ) ≤
      (n : ℚ) / a * signatureDensity s + signatureError s := by
  have hd := primeProd_pos hs
  have hd2 : ¬ 2 ∣ primeProd s := primeProd_not_dvd Nat.prime_two hs
    (fun h => (head_prime (hs h)).2.1 dvd_rfl)
  rw [sift_mul_card true (Nat.mul_pos hd ha) (fun _ h => (Nat.prime_two.dvd_mul.mp h).elim hd2 ha2)]
  · let d := primeProd s * a
    have hd' : (0 : ℚ) < d := by exact_mod_cast Nat.mul_pos hd ha
    have hN : ((n / d : ℕ) : ℚ) ≤ (n : ℚ) / d :=
      (le_div_iff₀ hd').mpr (by exact_mod_cast Nat.div_mul_le_self n d)
    have hh := (sift_estimate true (headPrimes \ s)
      (fun p hp => ⟨(head_prime (mem_sdiff.mp hp).1).1, fun _ => (head_prime (mem_sdiff.mp hp).1).2.1⟩)
      (n / d) (n / d : ℕ) le_rfl (by linarith)).2
    simp only [parityDensity, if_true] at hh
    have hratio := ratio_nonneg (P := headPrimes \ s) (fun p hp => (head_prime (mem_sdiff.mp hp).1).1)
    calc
      _ ≤ _ := hh
      _ ≤ (n : ℚ) / d * (1/2) * ratio (headPrimes \ s) + signatureError s := by
        exact add_le_add_left (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hN (by norm_num : (0 : ℚ) ≤ 1/2)) hratio) _
      _ = _ := by simp [d, signatureDensity, Nat.cast_mul]; ring
  · intro p hp
    refine ⟨(head_prime (mem_sdiff.mp hp).1).1, fun h => ?_⟩
    exact ((head_prime (mem_sdiff.mp hp).1).1.dvd_mul.mp h).elim
      (primeProd_not_dvd (head_prime (mem_sdiff.mp hp).1).1 hs (mem_sdiff.mp hp).2) (hpa p hp)

private theorem fiber_bound {n : ℕ} {s : Finset ℕ} (hn : 200000 ≤ n) (hs : s ⊆ headPrimes) :
    ((fiber n s).card : ℚ) ≤ (n : ℚ) * signatureMass s := by
  have hh := fiber_scaled_bound (n := n) hs (a := 1) (by decide) (by decide)
    (fun p hp => (head_prime (mem_sdiff.mp hp).1).1.not_dvd_one)
  rw [mul_one, ← fiber_eq hs, Nat.cast_one, div_one] at hh
  have hn' : (200000 : ℚ) ≤ n := by exact_mod_cast hn
  unfold signatureMass
  have he : 0 ≤ signatureError s := by unfold signatureError; positivity
  nlinarith [mul_nonneg he (sub_nonneg.mpr hn')]

private def tailWeight (v : ℕ) : ℚ := ∑ p ∈ v.primeFactors \ headPrimes, (p : ℚ)⁻¹

private theorem tailWeight_nonneg (v : ℕ) : 0 ≤ tailWeight v :=
  sum_nonneg fun _ _ => by positivity

private theorem profile_lower {n v : ℕ} {s : Finset ℕ} (hv : v ∈ fiber n s) :
    ratio s * (1 - tailWeight v) ≤ profile v := by
  obtain ⟨hv, hsig⟩ := mem_filter.mp hv
  have hv₀ := (mem_Ioc.mp (mem_oddRange.mp hv).1).1
  have hss : s ⊆ v.primeFactors := by
    rw [← hsig, signature_eq hv₀]
    exact inter_subset_left
  have he : v.primeFactors \ s = v.primeFactors \ headPrimes := by
    rw [← hsig, signature_eq hv₀]; ext x; simp [and_left_comm, and_comm]
  unfold profile ratio
  rw [← sdiff_union_of_subset hss, prod_union sdiff_disjoint, he, mul_comm]
  apply mul_le_mul_of_nonneg_right
  · exact ratio_lower (fun p hp => Nat.prime_of_mem_primeFactors (mem_sdiff.mp hp).1)
  · exact ratio_nonneg (fun p hp => Nat.prime_of_mem_primeFactors (hss hp))

private def smallTailPrimes := (Ioc 13 1000).filter Nat.Prime

private abbrev tailCandidate (p : ℕ) := p = 17 ∨ p = 19 ∨ p = 23 ∨ p.Coprime 223092870

private theorem tail_candidate {p : ℕ} (h : 13 < p) (hp : Nat.Prime p) : tailCandidate p := by
  unfold tailCandidate
  by_cases h17 : p = 17
  · exact Or.inl h17
  by_cases h19 : p = 19
  · exact Or.inr (Or.inl h19)
  by_cases h23 : p = 23
  · exact Or.inr (Or.inr (Or.inl h23))
  refine Or.inr (Or.inr (Or.inr (hp.coprime_iff_not_dvd.mpr ?_)))
  intro hd
  change p ∣ 2*3*5*7*11*13*17*19*23 at hd
  simp only [hp.dvd_mul] at hd
  have h2 : ¬ p ∣ 2 := fun hq => by
    have := Nat.le_of_dvd (by decide : 0 < 2) hq
    omega
  have h3 : ¬ p ∣ 3 := fun hq => by
    have := Nat.le_of_dvd (by decide : 0 < 3) hq
    omega
  have h5 : ¬ p ∣ 5 := fun hq => by
    have := Nat.le_of_dvd (by decide : 0 < 5) hq
    omega
  have h7 : ¬ p ∣ 7 := fun hq => by
    have := Nat.le_of_dvd (by decide : 0 < 7) hq
    omega
  have h11 : ¬ p ∣ 11 := fun hq => by
    have := Nat.le_of_dvd (by decide : 0 < 11) hq
    omega
  have h13 : ¬ p ∣ 13 := fun hq => by
    have := Nat.le_of_dvd (by decide : 0 < 13) hq
    omega
  have hd17 : ¬ p ∣ 17 := fun hq => h17 ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp hq)
  have hd19 : ¬ p ∣ 19 := fun hq => h19 ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp hq)
  have hd23 : ¬ p ∣ 23 := fun hq => h23 ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp hq)
  simp only [h2, h3, h5, h7, h11, h13, hd17, hd19, hd23, or_self] at hd

-- The finite sums use reciprocal terms rounded upward to multiples of $10^{-8}$.
private def recipChunk (k a b : ℕ) : ℕ :=
  ∑ p ∈ Ioc a b, if tailCandidate p then (100000000 + (p^k - 1)) / p^k else 0

private theorem recipChunk_add (k a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c) :
    recipChunk k a b + recipChunk k b c = recipChunk k a c :=
  sum_Ioc_consecutive _ hab hbc

private theorem rounded_reciprocal {d : ℕ} (hd : 0 < d) :
    (d : ℚ)⁻¹ ≤ (((100000000 + (d-1))/d : ℕ) : ℚ) / 100000000 := by
  have hd' : (0 : ℚ) < d := by exact_mod_cast hd
  rw [← one_div]
  apply (div_le_div_iff₀ hd' (by norm_num)).mpr
  rw [one_mul]
  have he := Nat.mod_add_div (100000000 + (d-1)) d
  have hm := Nat.mod_lt (100000000 + (d-1)) hd
  exact_mod_cast (show 100000000 ≤ (100000000 + (d-1))/d * d by rw [mul_comm]; omega)

private theorem recipChunk_majorizes (k : ℕ) :
    (∑ p ∈ smallTailPrimes, ((p : ℚ)^k)⁻¹) ≤ (recipChunk k 13 1000 : ℚ) / 100000000 := by
  unfold smallTailPrimes recipChunk
  rw [Nat.cast_sum, Finset.sum_div, sum_filter]
  apply sum_le_sum
  intro p hp
  by_cases h : Nat.Prime p
  · rw [if_pos h, if_pos (tail_candidate (mem_Ioc.mp hp).1 h), ← Nat.cast_pow]
    exact rounded_reciprocal (pow_pos h.pos _)
  · rw [if_neg h]
    positivity

set_option maxRecDepth 2000 in
private theorem recipChunk_100 : recipChunk 1 13 100 ≤ 45879465 ∧ recipChunk 2 13 100 ≤ 1472800 := by
  decide +kernel

set_option maxRecDepth 2000 in
private theorem recipChunk_200 : recipChunk 1 100 200 ≤ 14621698 ∧ recipChunk 2 100 200 ≤ 107091 := by
  decide +kernel

set_option maxRecDepth 2000 in
private theorem recipChunk_300 : recipChunk 1 200 300 ≤ 6382141 ∧ recipChunk 2 200 300 ≤ 25699 := by
  decide +kernel

set_option maxRecDepth 2000 in
private theorem recipChunk_400 : recipChunk 1 300 400 ≤ 4592119 ∧ recipChunk 2 300 400 ≤ 13276 := by
  decide +kernel

set_option maxRecDepth 2000 in
private theorem recipChunk_500 : recipChunk 1 400 500 ≤ 3793309 ∧ recipChunk 2 400 500 ≤ 8505 := by
  decide +kernel

set_option maxRecDepth 2000 in
private theorem recipChunk_600 : recipChunk 1 500 600 ≤ 2533357 ∧ recipChunk 2 500 600 ≤ 4605 := by
  decide +kernel

set_option maxRecDepth 2000 in
private theorem recipChunk_700 : recipChunk 1 600 700 ≤ 2486064 ∧ recipChunk 2 600 700 ≤ 3877 := by
  decide +kernel

set_option maxRecDepth 2000 in
private theorem recipChunk_800 : recipChunk 1 700 800 ≤ 1875274 ∧ recipChunk 2 700 800 ≤ 2524 := by
  decide +kernel

set_option maxRecDepth 2000 in
private theorem recipChunk_900 : recipChunk 1 800 900 ≤ 2000840 ∧ recipChunk 2 800 900 ≤ 2368 := by
  decide +kernel

set_option maxRecDepth 2000 in
private theorem recipChunk_1000 : recipChunk 1 900 1000 ≤ 1575758 ∧ recipChunk 2 900 1000 ≤ 1663 := by
  decide +kernel

private theorem recipChunk_total (k : ℕ) : recipChunk k 13 1000 =
    recipChunk k 13 100 + recipChunk k 100 200 + recipChunk k 200 300 +
      recipChunk k 300 400 + recipChunk k 400 500 + recipChunk k 500 600 +
      recipChunk k 600 700 + recipChunk k 700 800 + recipChunk k 800 900 +
      recipChunk k 900 1000 := by
  rw [← recipChunk_add k 13 900 1000 (by decide) (by decide),
    ← recipChunk_add k 13 800 900 (by decide) (by decide),
    ← recipChunk_add k 13 700 800 (by decide) (by decide),
    ← recipChunk_add k 13 600 700 (by decide) (by decide),
    ← recipChunk_add k 13 500 600 (by decide) (by decide),
    ← recipChunk_add k 13 400 500 (by decide) (by decide),
    ← recipChunk_add k 13 300 400 (by decide) (by decide),
    ← recipChunk_add k 13 200 300 (by decide) (by decide),
    ← recipChunk_add k 13 100 200 (by decide) (by decide)]

private theorem small_tail_bounds :
    (∑ p ∈ smallTailPrimes, ((p : ℚ)^2)⁻¹) ≤ 33/2000 ∧
    (∑ p ∈ smallTailPrimes, (p : ℚ)⁻¹) ≤ 43/50 := by
  have h₁ : recipChunk 1 13 1000 ≤ 86000000 := by
    rw [recipChunk_total]
    have h100 := recipChunk_100.1
    have h200 := recipChunk_200.1
    have h300 := recipChunk_300.1
    have h400 := recipChunk_400.1
    have h500 := recipChunk_500.1
    have h600 := recipChunk_600.1
    have h700 := recipChunk_700.1
    have h800 := recipChunk_800.1
    have h900 := recipChunk_900.1
    have h1000 := recipChunk_1000.1
    omega
  have h₂ : recipChunk 2 13 1000 ≤ 1650000 := by
    rw [recipChunk_total]
    have h100 := recipChunk_100.2
    have h200 := recipChunk_200.2
    have h300 := recipChunk_300.2
    have h400 := recipChunk_400.2
    have h500 := recipChunk_500.2
    have h600 := recipChunk_600.2
    have h700 := recipChunk_700.2
    have h800 := recipChunk_800.2
    have h900 := recipChunk_900.2
    have h1000 := recipChunk_1000.2
    omega
  have he₁ : (recipChunk 1 13 1000 : ℚ) ≤ 86000000 := by exact_mod_cast h₁
  have he₂ : (recipChunk 2 13 1000 : ℚ) ≤ 1650000 := by exact_mod_cast h₂
  refine ⟨(recipChunk_majorizes 2).trans (by linarith), ?_⟩
  simpa only [pow_one] using (recipChunk_majorizes 1).trans (by linarith :
    (recipChunk 1 13 1000 : ℚ) / 100000000 ≤ 43/50)

private theorem mem_smallTailPrimes {p : ℕ} :
    p ∈ smallTailPrimes ↔ (13 < p ∧ p ≤ 1000) ∧ Nat.Prime p := by
  simp [smallTailPrimes]

private theorem tail_bound_aux {L : Finset ℕ}
    (hL : ∀ p : ℕ, p ∈ L ↔ (13 < p ∧ p ≤ 1000) ∧ Nat.Prime p)
    (hLsum : (∑ p ∈ L, ((p : ℚ)^2)⁻¹) ≤ 33/2000 ∧
      (∑ p ∈ L, (p : ℚ)⁻¹) ≤ 43/50)
    {n : ℕ} {s : Finset ℕ} (hn : 200000 ≤ n) (hs : s ⊆ headPrimes) :
    ∑ v ∈ fiber n s, tailWeight v ≤ (n : ℚ) * tailMass s := by
  let F := fiber n s
  let D := primeProd s
  let B := (Ioc 1000 n).filter Nat.Prime
  let P := L ∪ B
  have hD : (0 : ℚ) < D := by exact_mod_cast primeProd_pos hs
  have hδ : 0 ≤ signatureDensity s := by
    apply div_nonneg _ (by positivity)
    exact ratio_nonneg fun p hp => (head_prime (mem_sdiff.mp hp).1).1
  have hE : 0 ≤ signatureError s := by unfold signatureError; positivity
  have hPb (p : ℕ) (hp : p ∈ P) : 13 < p ∧ Nat.Prime p := by
    rcases mem_union.mp hp with hp | hp
    · exact ⟨((hL _).mp hp).1.1, ((hL _).mp hp).2⟩
    · have h := (mem_Ioc.mp (mem_filter.mp hp).1).1
      exact ⟨by omega, (mem_filter.mp hp).2⟩
  have hU (p : ℕ) (hp : p ∈ P) :
      (((F.filter (p ∣ ·)).card : ℕ) : ℚ) ≤ (n : ℚ) / p * signatureDensity s + signatureError s := by
    obtain ⟨h13, hprime⟩ := hPb p hp
    have hp2 : ¬ 2 ∣ p := by
      intro h
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hprime).mp h
      omega
    rw [show F = fiber n s from rfl, fiber_mul hs hprime h13]
    exact fiber_scaled_bound hs hprime.pos hp2 (fun q hq h =>
      h13.not_ge (by
        have e := (Nat.prime_dvd_prime_iff_eq (head_prime (mem_sdiff.mp hq).1).1 hprime).mp h
        exact e ▸ (head_prime (mem_sdiff.mp hq).1).2.2))
  have hV (p : ℕ) (hp : p ∈ P) :
      (((F.filter (p ∣ ·)).card : ℕ) : ℚ) ≤ (n : ℚ) / ((D : ℚ) * p) := by
    obtain ⟨h13, hprime⟩ := hPb p hp
    rw [show F = fiber n s from rfl, fiber_mul hs hprime h13]
    have he := card_le_card (show (sift true (headPrimes \ s) n).filter (D * p ∣ ·) ⊆
        (interval n).filter (D * p ∣ ·) from filter_subset_filter _ (filter_subset _ _))
    rw [Nat.Ioc_filter_dvd_card_eq_div] at he
    have hp' : (0 : ℚ) < p := by exact_mod_cast hprime.pos
    refine (show _ ≤ ((n / (D*p) : ℕ) : ℚ) by exact_mod_cast he).trans ?_
    apply (le_div_iff₀ (mul_pos hD hp')).mpr
    exact_mod_cast Nat.div_mul_le_self n (D*p)
  have hcount (v : ℕ) (hv : v ∈ F) : tailWeight v = ∑ p ∈ P, if p ∣ v then (p : ℚ)⁻¹ else 0 := by
    have hv' := mem_oddRange.mp ((mem_filter.mp hv).1)
    have hv₀ := (mem_Ioc.mp hv'.1).1
    have hv₁ := (mem_Ioc.mp hv'.1).2
    rw [← sum_filter, tailWeight]
    apply congrArg (fun U : Finset ℕ => ∑ p ∈ U, (p : ℚ)⁻¹)
    ext p
    simp only [mem_sdiff, Nat.mem_primeFactors, mem_filter]
    constructor
    · rintro ⟨⟨hp, hd, _⟩, hno⟩
      have hp2 : ¬ 2 ∣ p := fun h => hv'.2 (h.trans hd)
      have h13 : 13 < p := lt_of_not_ge (fun h => hno (head_contains hp hp2 h))
      refine ⟨?_,hd⟩
      by_cases h : p ≤ 1000
      · exact mem_union_left _ ((hL _).mpr ⟨⟨h13,h⟩, hp⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,
          (Nat.le_of_dvd hv₀ hd).trans hv₁⟩, hp⟩)
    · rintro ⟨hp,hd⟩
      exact ⟨⟨(hPb p hp).2, hd, hv₀.ne'⟩, fun h => (hPb p hp).1.not_ge (head_prime h).2.2⟩
  have hsum : ∑ v ∈ F, tailWeight v = ∑ p ∈ P, (p : ℚ)⁻¹ * ((F.filter (p ∣ ·)).card : ℚ) := by
    calc
      _ = ∑ v ∈ F, ∑ p ∈ P, if p ∣ v then (p : ℚ)⁻¹ else 0 := sum_congr rfl hcount
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro p hp
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  have hdis : Disjoint L B := by
    rw [Finset.disjoint_left]
    intro p hp hq
    have h₁ := ((hL _).mp hp).1.2
    have h₂ := (mem_Ioc.mp (mem_filter.mp hq).1).1
    omega
  have hn' : (200000 : ℚ) ≤ n := by exact_mod_cast hn
  have hsm : ∑ p ∈ L, (p : ℚ)⁻¹ * ((F.filter (p ∣ ·)).card : ℚ) ≤
      (n : ℚ) * (signatureDensity s * (33/2000) + signatureError s * (43/50) / 200000) := by
    calc
      _ ≤ ∑ p ∈ L, ((n : ℚ) * signatureDensity s * ((p : ℚ)^2)⁻¹ +
          signatureError s * (p : ℚ)⁻¹) := by
        apply sum_le_sum
        intro p hp
        have hu := mul_le_mul_of_nonneg_left (hU p (mem_union_left _ hp)) (by positivity : 0 ≤ (p : ℚ)⁻¹)
        have he : (p : ℚ)⁻¹ * ((n : ℚ) / p * signatureDensity s + signatureError s) =
            (n : ℚ) * signatureDensity s * ((p : ℚ)^2)⁻¹ + signatureError s * (p : ℚ)⁻¹ := by
          rw [div_eq_mul_inv, ← inv_pow]; ring
        exact hu.trans_eq he
      _ ≤ _ := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum]
        have h₁ := mul_le_mul_of_nonneg_left hLsum.1 (mul_nonneg (by positivity : 0 ≤ (n : ℚ)) hδ)
        have h₂ := mul_le_mul_of_nonneg_left hLsum.2 hE
        nlinarith [mul_nonneg hE (sub_nonneg.mpr hn')]
  have hB : ∑ p ∈ B, (p : ℚ)⁻¹ * ((F.filter (p ∣ ·)).card : ℚ) ≤ (n : ℚ) / (1996 * D) := by
    calc
      _ ≤ ∑ p ∈ B, ((n : ℚ) / D) * ((p : ℚ)^2)⁻¹ := by
        apply sum_le_sum
        intro p hp
        have hu := mul_le_mul_of_nonneg_left (hV p (mem_union_right _ hp)) (by positivity : 0 ≤ (p : ℚ)⁻¹)
        have he : (p : ℚ)⁻¹ * ((n : ℚ) / (D * p)) = ((n : ℚ) / D) * ((p : ℚ)^2)⁻¹ := by
          rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv, ← inv_pow]; ring
        exact hu.trans_eq he
      _ ≤ ((n : ℚ) / D) * (1 / (4*499)) := by
        rw [← mul_sum]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact odd_inv_sq (k := 499) (n := n) (by decide) B (by
          intro p hp
          obtain ⟨hm,hp⟩ := mem_filter.mp hp
          obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hm
          exact ⟨by omega, hp.eq_two_or_odd.resolve_left (by omega), h₂⟩)
      _ = _ := by norm_num; ring
  change ∑ v ∈ F, tailWeight v ≤ _
  rw [hsum, show P = _ from rfl, sum_union hdis]
  unfold tailMass
  calc
    _ ≤ _ := add_le_add hsm hB
    _ = _ := by dsimp [D]; ring

private theorem tail_bound {n : ℕ} {s : Finset ℕ} (hn : 200000 ≤ n) (hs : s ⊆ headPrimes) :
    ∑ v ∈ fiber n s, tailWeight v ≤ (n : ℚ) * tailMass s :=
  tail_bound_aux (L := smallTailPrimes) (fun _ => mem_smallTailPrimes) small_tail_bounds hn hs

private def roughBound (s : Finset ℕ) (y : ℚ) : ℚ :=
  if y < ratio s then min (signatureMass s) (tailMass s / (1 - y / ratio s))
  else signatureMass s

private def distributionBound (y : ℚ) : ℚ := ∑ s ∈ headPrimes.powerset, roughBound s y

private theorem rough_card {n : ℕ} (hn : 200000 ≤ n) (y : ℚ) :
    (((oddRange n).filter (fun v => profile v < y)).card : ℚ) ≤ (n : ℚ) * distributionBound y := by
  let R := (oddRange n).filter (fun v => profile v < y)
  have he : (R.card : ℚ) = ∑ s ∈ headPrimes.powerset,
      (((fiber n s).filter (fun v => profile v < y)).card : ℚ) := by
    rw [card_eq_sum_card_fiberwise (f := signature) (t := headPrimes.powerset)
      (fun v _ => mem_powerset.mpr (filter_subset _ _)), Nat.cast_sum]
    apply sum_congr rfl
    intro s _
    congr 2
    ext v
    simp [R, fiber, and_assoc, and_comm]
  change (R.card : ℚ) ≤ _
  rw [he, distributionBound, mul_sum]
  apply sum_le_sum
  intro s hs
  have hsub := mem_powerset.mp hs
  let T := (fiber n s).filter (fun v => profile v < y)
  have hT : (T.card : ℚ) ≤ (n : ℚ) * signatureMass s :=
    (show (T.card : ℚ) ≤ (fiber n s).card by exact_mod_cast card_filter_le _ _).trans (fiber_bound hn hsub)
  unfold roughBound
  split_ifs with h
  · rw [mul_min_of_nonneg _ _ (by positivity)]
    refine le_min hT ?_
    have hp : 0 < ratio s := ratio_pos (fun p hp => (head_prime (hsub hp)).1)
    have hw : 0 < 1 - y / ratio s := sub_pos.mpr ((div_lt_one hp).mpr h)
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hw).mpr
    calc
      _ = ∑ v ∈ T, (1 - y / ratio s) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ v ∈ T, tailWeight v := by
        apply sum_le_sum
        intro v hv
        obtain ⟨hf,hy⟩ := mem_filter.mp hv
        have hc := (profile_lower hf).trans_lt hy
        have hl : 1 - tailWeight v < y / ratio s :=
          (lt_div_iff₀ hp).mpr (by rwa [mul_comm (1 - tailWeight v)])
        linarith
      _ ≤ ∑ v ∈ fiber n s, tailWeight v :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun v _ _ => tailWeight_nonneg v)
      _ ≤ _ := tail_bound hn hsub
  · exact hT

private theorem resource_certificate : distributionBound (33/40) ≤ 7/24 := by
  decide +kernel

-- At each upper endpoint the bound is smaller than the available budget at the lower endpoint.
private theorem distribution_315 :
    distributionBound (315/1000) ≤ (61/125) * (200/1000)^2 - 1/1000 := by
  decide +kernel

private theorem distribution_498 :
    distributionBound (498/1000) ≤ (61/125) * (315/1000)^2 - 1/1000 := by
  decide +kernel

private theorem distribution_614 :
    distributionBound (614/1000) ≤ (61/125) * (498/1000)^2 - 1/1000 := by
  decide +kernel

private theorem distribution_651 :
    distributionBound (651/1000) ≤ (61/125) * (614/1000)^2 - 1/1000 := by
  decide +kernel

private theorem distribution_671 :
    distributionBound (671/1000) ≤ (61/125) * (651/1000)^2 - 1/1000 := by
  decide +kernel

private theorem distribution_715 :
    distributionBound (715/1000) ≤ (61/125) * (671/1000)^2 - 1/1000 := by
  decide +kernel

private theorem distribution_771 :
    distributionBound (771/1000) ≤ (61/125) * (715/1000)^2 - 1/1000 := by
  decide +kernel

private theorem distribution_823 :
    distributionBound (823/1000) ≤ (61/125) * (771/1000)^2 - 1/1000 := by
  decide +kernel

private theorem distribution_882 :
    distributionBound (882/1000) ≤ (61/125) * (823/1000)^2 - 1/1000 := by
  decide +kernel

private theorem distribution_944 :
    distributionBound (944/1000) ≤ (61/125) * (882/1000)^2 - 1/1000 := by
  decide +kernel

private theorem distribution_969 :
    distributionBound (969/1000) ≤ (61/125) * (944/1000)^2 - 1/1000 := by
  decide +kernel

private theorem distribution_970 :
    distributionBound (970/1000) ≤ (61/125) * (969/1000)^2 - 1/1000 := by
  decide +kernel


private theorem profile_pos (v : ℕ) : 0 < profile v :=
  ratio_pos fun _ => Nat.prime_of_mem_primeFactors

private theorem prod_budget (P : Finset ℕ) (f : ℕ → ℚ) (h : ∀ p ∈ P, 0 ≤ f p) :
    (∏ p ∈ P, (1 + f p)) * (1 - ∑ p ∈ P, f p) ≤ 1 := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p P hpin ih =>
    have hp := h p (mem_insert_self _ _)
    have hP : ∀ q ∈ P, 0 ≤ f q := fun q hq => h q (mem_insert_of_mem hq)
    rw [prod_insert hpin, sum_insert hpin]
    calc
      _ = (∏ q ∈ P, (1 + f q)) * ((1 + f p) * (1 - (f p + ∑ q ∈ P, f q))) := by ring
      _ ≤ (∏ q ∈ P, (1 + f q)) * (1 - ∑ q ∈ P, f q) := by
        apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun q hq => by linarith [hP q hq])
        nlinarith [mul_nonneg hp (sum_nonneg hP), sq_nonneg (f p)]
      _ ≤ _ := ih hP

private def momentFactor (p : ℕ) : ℚ := ((p : ℚ) / (p - 1 : ℚ))^4 - 1

private theorem momentFactor_nonneg {p : ℕ} (hp : Nat.Prime p) : 0 ≤ momentFactor p := by
  have h : (1 : ℚ) < p := by exact_mod_cast hp.one_lt
  have h' : (1 : ℚ) ≤ (p : ℚ) / ((p : ℚ) - 1) :=
    (le_div_iff₀ (sub_pos.mpr h)).mpr (by linarith)
  unfold momentFactor
  exact sub_nonneg.mpr (by simpa using pow_le_pow_left₀ (by norm_num : (0 : ℚ) ≤ 1) h' 4)

private theorem momentFactor_bound {p : ℕ} (hp : 11 ≤ p) : momentFactor p ≤ 6 / (p : ℚ) := by
  have hp' : (11 : ℚ) ≤ p := by exact_mod_cast hp
  have hpos : (0 : ℚ) < (p : ℚ) - 1 := by linarith
  let w : ℚ := 1 / ((p : ℚ) - 1)
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hw' : w ≤ 1/10 := by dsimp [w]; apply (div_le_iff₀ hpos).mpr; linarith
  have hw2 : w^2 ≤ w/10 := by nlinarith [mul_le_mul_of_nonneg_right hw' hw]
  have hw3 : w^3 ≤ w/100 := by nlinarith [mul_le_mul_of_nonneg_right hw2 hw]
  have hw4 : w^4 ≤ w/1000 := by nlinarith [mul_le_mul_of_nonneg_right hw3 hw]
  have he : (p : ℚ) / ((p : ℚ) - 1) = 1 + w := by dsimp [w]; field_simp; ring
  unfold momentFactor
  rw [he]
  calc
    _ ≤ 5*w := by nlinarith
    _ ≤ _ := by
      dsimp [w]
      rw [mul_one_div]
      apply (div_le_div_iff₀ hpos (by linarith : (0 : ℚ) < p)).mpr
      linarith

/-- A fourth inverse moment controls the ranks below the first interval of the table. -/
private theorem moment_bound (n : ℕ) : ∑ v ∈ oddRange n, (profile v)⁻¹ ^ 4 ≤ 6 * (n : ℚ) := by
  let P := (Icc 3 n).filter Nat.Prime
  let c := momentFactor
  have hP (p : ℕ) (hp : p ∈ P) : Nat.Prime p := (mem_filter.mp hp).2
  have hnon (p : ℕ) (hp : p ∈ P) : 0 ≤ c p := momentFactor_nonneg (hP p hp)
  have hPf (v : ℕ) (hv : v ∈ oddRange n) : v.primeFactors ⊆ P := by
    intro p hp
    obtain ⟨hprime,hd,hv0⟩ := Nat.mem_primeFactors.mp hp
    obtain ⟨hv',ho⟩ := mem_oddRange.mp hv
    have h2 : p ≠ 2 := fun h => ho (h ▸ hd)
    have hp2 := hprime.two_le
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hv0) hd).trans (mem_Ioc.mp hv').2⟩, hprime⟩
  have hunfold (v : ℕ) (hv : v ∈ oddRange n) : (profile v)⁻¹ ^ 4 =
      ∑ t ∈ P.powerset, if t ⊆ v.primeFactors then ∏ p ∈ t, c p else 0 := by
    have h1 : (profile v)⁻¹ ^ 4 = ∏ p ∈ v.primeFactors, (1 + c p) := by
      rw [profile, ratio, ← prod_inv_distrib, ← prod_pow]
      apply prod_congr rfl
      intro p hp
      have hp' : (1 : ℚ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
      have hno : (p : ℚ) - 1 ≠ 0 := by linarith
      have hp0 : (p : ℚ) ≠ 0 := by linarith
      have he : (1 - 1 / (p : ℚ))⁻¹ = (p : ℚ) / ((p : ℚ) - 1) := by
        rw [← inv_div]; field_simp
      unfold c momentFactor
      rw [he]; ring
    have hfil : P.filter (· ∈ v.primeFactors) = v.primeFactors := by
      ext p
      exact mem_filter.trans ⟨And.right, fun h => ⟨hPf v hv h,h⟩⟩
    calc
      _ = ∏ p ∈ P, (1 + if p ∈ v.primeFactors then c p else 0) := by
        rw [h1]
        nth_rw 1 [← hfil]
        rw [prod_filter]
        apply prod_congr rfl
        intro p _
        by_cases h : p ∈ v.primeFactors <;> simp only [h, if_true, if_false, add_zero]
      _ = _ := by
        rw [prod_one_add]
        apply sum_congr rfl
        intro t ht
        split_ifs with h
        · exact prod_congr rfl (fun p hp => if_pos (h hp))
        · obtain ⟨p,hp,hpv⟩ : ∃ p ∈ t, p ∉ v.primeFactors := by
            by_contra! h'; exact h h'
          exact prod_eq_zero hp (if_neg hpv)
  have hmoment : ∑ v ∈ oddRange n, (profile v)⁻¹ ^ 4 ≤
      (n : ℚ) * ∏ p ∈ P, (1 + c p / (p : ℚ)) := by
    calc
      _ = ∑ t ∈ P.powerset, (((oddRange n).filter (fun v => t ⊆ v.primeFactors)).card : ℚ) *
          ∏ p ∈ t, c p := by
        rw [show (∑ v ∈ oddRange n, (profile v)⁻¹ ^ 4) = _ from sum_congr rfl hunfold, sum_comm]
        apply sum_congr rfl
        intro t ht
        rw [← sum_filter, sum_const, nsmul_eq_mul]
      _ ≤ ∑ t ∈ P.powerset, (n : ℚ) * ∏ p ∈ t, c p / (p : ℚ) := by
        apply sum_le_sum
        intro t ht
        have hs := mem_powerset.mp ht
        let d := ∏ p ∈ t, p
        have hd : 0 < d := prod_pos (fun p hp => (hP p (hs hp)).pos)
        have hdc : (0 : ℚ) < d := by exact_mod_cast hd
        have hsub : (oddRange n).filter (fun v => t ⊆ v.primeFactors) ⊆ (interval n).filter (d ∣ ·) := by
          intro v hv
          obtain ⟨hv, hv'⟩ := mem_filter.mp hv
          exact mem_filter.mpr ⟨(mem_oddRange.mp hv).1,
            (prod_dvd_prod_of_subset _ _ id hv').trans (Nat.prod_primeFactors_dvd v)⟩
        have hc := card_le_card hsub
        rw [Nat.Ioc_filter_dvd_card_eq_div] at hc
        have hcle : (((oddRange n).filter (fun v => t ⊆ v.primeFactors)).card : ℚ) ≤ (n : ℚ) / d := by
          refine (show _ ≤ ((n/d : ℕ) : ℚ) by exact_mod_cast hc).trans ?_
          exact (le_div_iff₀ hdc).mpr (by exact_mod_cast Nat.div_mul_le_self n d)
        have he : (∏ p ∈ t, c p / (p : ℚ)) = (∏ p ∈ t, c p) / (d : ℚ) := by
          rw [prod_div_distrib, Nat.cast_prod]
        rw [he]
        calc
          _ ≤ (n : ℚ) / d * ∏ p ∈ t, c p :=
            mul_le_mul_of_nonneg_right hcle (prod_nonneg fun p hp => hnon p (hs hp))
          _ = _ := by ring
      _ = _ := by rw [← mul_sum, ← prod_one_add]
  let S : Finset ℕ := {3,5,7}
  let U := P \ S
  let T := P ∩ S
  let f (p : ℕ) := c p / (p : ℚ)
  have hfn (p : ℕ) (hp : p ∈ P) : 0 ≤ f p := div_nonneg (hnon p hp) (by positivity)
  have hU (p : ℕ) (hp : p ∈ U) : 11 ≤ p := by
    have hp₃ := (mem_Icc.mp (mem_filter.mp (mem_sdiff.mp hp).1).1).1
    by_contra! h
    have hh : ∀ p : Fin 11, 3 ≤ p.val → Nat.Prime p.val → p.val ∈ S := by decide
    exact (mem_sdiff.mp hp).2 (hh ⟨p,h⟩ hp₃ (hP p (mem_sdiff.mp hp).1))
  have hsU : ∑ p ∈ U, f p ≤ 3/8 := by
    have htail := odd_inv_sq (k := 4) (n := n) (by decide) U (by
      intro p hp
      have hp' := hU p hp
      have hpp := hP p (mem_sdiff.mp hp).1
      exact ⟨by omega, hpp.eq_two_or_odd.resolve_left (by omega),
        (mem_Icc.mp (mem_filter.mp (mem_sdiff.mp hp).1).1).2⟩)
    calc
      _ ≤ ∑ p ∈ U, 6 * ((p : ℚ)^2)⁻¹ := by
        apply sum_le_sum
        intro p hp
        have h := div_le_div_of_nonneg_right (momentFactor_bound (hU p hp)) (by positivity : 0 ≤ (p : ℚ))
        change c p / (p : ℚ) ≤ _
        simpa [c, div_div, sq, div_eq_mul_inv, mul_inv, mul_assoc] using h
      _ ≤ _ := by rw [← mul_sum]; linarith
  have hu : ∏ p ∈ U, (1 + f p) ≤ 8/5 := by
    have hh := prod_budget U f (fun p hp => hfn p (mem_sdiff.mp hp).1)
    have hz : (0 : ℚ) ≤ ∏ p ∈ U, (1 + f p) :=
      prod_nonneg fun p hp => by linarith [hfn p (mem_sdiff.mp hp).1]
    nlinarith [mul_nonneg hz (sub_nonneg.mpr hsU)]
  have ht : ∏ p ∈ T, (1 + f p) ≤ ∏ p ∈ S, (1 + f p) := by
    apply prod_le_prod_of_subset_of_one_le inter_subset_right
    · intro p hp
      linarith [hfn p (mem_inter.mp hp).1]
    · intro p hp _
      have hp' : Nat.Prime p := by
        simp [S] at hp
        rcases hp with rfl | rfl | rfl <;> decide
      exact le_add_of_nonneg_right (div_nonneg (momentFactor_nonneg hp') (by positivity))
  have hprod : ∏ p ∈ P, (1 + c p / (p : ℚ)) ≤ 6 := by
    have he : U ∪ T = P := by ext p; simp [U,T]; tauto
    have hd : Disjoint U T := by
      rw [Finset.disjoint_left]
      exact fun _ ha hb => (mem_sdiff.mp ha).2 (mem_inter.mp hb).2
    rw [← he, prod_union hd]
    calc
      _ ≤ (8/5 : ℚ) * ∏ p ∈ S, (1 + f p) :=
        mul_le_mul hu ht (prod_nonneg fun p hp => by linarith [hfn p (mem_inter.mp hp).1]) (by norm_num)
      _ ≤ _ := by decide +kernel
  exact hmoment.trans (by simpa [mul_comm] using mul_le_mul_of_nonneg_left hprod (by positivity : 0 ≤ (n : ℚ)))

private theorem rough_moment (n : ℕ) (y : ℚ) :
    (((oddRange n).filter (fun v => profile v ^ 2 < y)).card : ℚ) ≤ 6 * (n : ℚ) * y^2 := by
  let R := (oddRange n).filter (fun v => profile v ^ 2 < y)
  calc
    (R.card : ℚ) = ∑ v ∈ R, (1 : ℚ) := by simp
    _ ≤ ∑ v ∈ R, y^2 * (profile v)⁻¹ ^ 4 := by
      apply sum_le_sum
      intro v hv
      have hp := profile_pos v
      have h := (mem_filter.mp hv).2
      have he : (profile v ^ 2) ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h.le 2
      rw [← pow_mul] at he
      norm_num at he
      rw [inv_pow, ← div_eq_mul_inv]
      apply (le_div_iff₀ (pow_pos hp _)).mpr
      simpa using he
    _ ≤ _ := by
      rw [← mul_sum]
      have h : ∑ v ∈ R, (profile v)⁻¹ ^ 4 ≤ ∑ v ∈ oddRange n, (profile v)⁻¹ ^ 4 :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun v _ _ => by positivity)
      have h := h.trans (moment_bound n)
      simpa [mul_comm] using mul_le_mul_of_nonneg_left h (sq_nonneg y)

private noncomputable def scoreSort (Y : Finset ℕ) : List ℕ :=
  Y.toList.mergeSort (fun a b => decide (profile a ≤ profile b))

private theorem scoreSort_perm (Y : Finset ℕ) : (scoreSort Y).Perm Y.toList :=
  List.mergeSort_perm _ _

private theorem scoreSort_nodup (Y : Finset ℕ) : (scoreSort Y).Nodup :=
  (scoreSort_perm Y).nodup_iff.mpr (nodup_toList Y)

private theorem scoreSort_mem {Y : Finset ℕ} {a : ℕ} : a ∈ scoreSort Y ↔ a ∈ Y :=
  (scoreSort_perm Y).mem_iff.trans mem_toList

private theorem scoreSort_length (Y : Finset ℕ) : (scoreSort Y).length = Y.card :=
  (scoreSort_perm Y).length_eq.trans (length_toList Y)

private theorem scoreSort_sorted (Y : Finset ℕ) :
    (scoreSort Y).Pairwise (fun a b => profile a ≤ profile b) := by
  have h := List.pairwise_mergeSort (le := fun (a b : ℕ) => decide (profile a ≤ profile b))
    (fun a b c hab hbc => decide_eq_true (le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc)))
    (fun a b => by simpa using le_total (profile a) (profile b))
    Y.toList
  exact h.imp (fun h => of_decide_eq_true h)

private theorem select_smooth (Y : Finset ℕ) {m : ℕ} (hm : m ≤ Y.card) :
    ∃ T ⊆ Y, T.card = m ∧ ∀ a ∈ T, ∀ b ∈ Y \ T, profile b ≤ profile a := by
  let L := scoreSort Y
  let d := Y.card - m
  let T := (L.drop d).toFinset
  have hlen : L.length = Y.card := scoreSort_length Y
  refine ⟨T, ?_, ?_, ?_⟩
  · intro a ha
    exact scoreSort_mem.mp (List.mem_of_mem_drop (List.mem_toFinset.mp ha))
  · rw [show T = (L.drop d).toFinset from rfl, List.toFinset_card_of_nodup
      ((scoreSort_nodup Y).sublist (List.drop_sublist _ _)), List.length_drop, hlen]
    omega
  · intro a ha b hb
    obtain ⟨i,hi,hei⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp ha)
    obtain ⟨hbY,hbT⟩ := mem_sdiff.mp hb
    obtain ⟨j,hj,hej⟩ := List.mem_iff_getElem.mp (scoreSort_mem.mpr hbY)
    rw [List.getElem_drop] at hei
    change j < L.length at hj
    change L[j] = b at hej
    have hi' : d + i < L.length := by rw [List.length_drop] at hi; omega
    have hjd : j < d := by
      by_contra! hle
      apply hbT
      apply List.mem_toFinset.mpr
      have hj' : j - d < (L.drop d).length := by rw [List.length_drop]; omega
      have hh : (L.drop d)[j-d] = b := by
        simpa only [List.getElem_drop, Nat.add_sub_of_le hle] using hej
      exact hh ▸ List.getElem_mem hj'
    have hp := (scoreSort_sorted Y).rel_get_of_lt (a := ⟨j,hj⟩)
      (b := ⟨d+i,hi'⟩) (by change j < d+i; omega)
    change profile (L.get ⟨j,hj⟩) ≤ profile (L.get ⟨d+i,hi'⟩) at hp
    simpa only [List.get_eq_getElem, hei, hej] using hp

/-- Consecutive odd vertices at distance two or four are coprime. A set without a coprime
pair omits the integer $1$ and has successive gaps of at least six. -/
private theorem odd_endpoints {n : ℕ} {T : Finset ℕ} (hT : T ⊆ oddRange n)
    (hTc : T.card = n/3 - n/6 + 1) (hm : 2 ≤ T.card) :
    ∃ a ∈ T, ∃ b ∈ T, a ≠ b ∧ a.Coprime b := by
  by_contra! hno
  let e := T.orderEmbOfFin (rfl : T.card = T.card)
  have em (i : Fin T.card) : e i ∈ T := orderEmbOfFin_mem _ _ i
  have eo (i : Fin T.card) : (e i) % 2 = 1 := by
    have h := (mem_oddRange.mp (hT (em i))).2
    omega
  have en (i : Fin T.card) : 0 < e i ∧ e i ≤ n := mem_Ioc.mp (mem_oddRange.mp (hT (em i))).1
  have hstep {i j : Fin T.card} (hij : i < j) : e i + 6 ≤ e j := by
    have hlt : e i < e j := e.strictMono hij
    by_contra! hle
    have he : e j - e i = 2 ∨ e j - e i = 4 := by have := eo i; have := eo j; omega
    have h2 : (e i).Coprime 2 := Nat.coprime_two_right.mpr (by exact ⟨(e i)/2, by have := eo i; omega⟩)
    have h4 : (e i).Coprime 4 := by
      simpa only [show (4:ℕ) = 2*2 by decide, Nat.coprime_mul_iff_right] using And.intro h2 h2
    exact hno _ (em i) _ (em j) hlt.ne ((Nat.coprime_sub_self_right hlt.le).mp (he.elim (· ▸ h2) (· ▸ h4)))
  have hbase : 3 ≤ e ⟨0, by omega⟩ := by
    by_contra! hlt
    let i : Fin T.card := ⟨0,by omega⟩
    let j : Fin T.card := ⟨1,by omega⟩
    have hpos := (en i).1
    have hodd := eo i
    have h1 : e i = 1 := by change e i < 3 at hlt; omega
    have hij : i < j := by change 0 < 1; decide
    exact hno _ (em i) _ (em j) (e.strictMono hij).ne (by simp [h1])
  have hbound (j : ℕ) (hj : j < T.card) : 6*j+3 ≤ e ⟨j,hj⟩ := by
    induction j with
    | zero => exact hbase
    | succ j ih =>
      have hj' : j < T.card := by omega
      have he := hstep (i := ⟨j,hj'⟩) (j := ⟨j+1,hj⟩) (by simp)
      have h := ih hj'
      omega
  have hz : T.card - 1 < T.card := by omega
  have h := hbound (T.card-1) hz
  have hn := (en ⟨T.card-1,hz⟩).2
  omega

private theorem skeleton {T : Finset ℕ} {k a b : ℕ} (hk : 0 < k) (hm : k+1 ≤ T.card)
    (ha : a ∈ T) (hb : b ∈ T) (hab : a ≠ b) :
    ∃ o : Fin (k+1) ↪ ℕ, (∀ i, o i ∈ T) ∧ o 0 = a ∧ o (Fin.last k) = b ∧
      ∀ i : Fin k, 0 < i.val → i.val+1 < k → profile (o i.castSucc) ≤ profile (o i.succ) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  let U := (T.erase a).erase b
  have hcard : U.card = T.card - 2 := by
    have hb' : b ∈ T.erase a := mem_erase.mpr ⟨hab.symm,hb⟩
    rw [show U = (T.erase a).erase b from rfl, card_erase_of_mem hb', card_erase_of_mem ha]
    omega
  obtain ⟨V,hV,hVcard⟩ := exists_subset_card_eq (s := U) (n := j) (by omega)
  let L := scoreSort V
  have hlen : L.length = j := (scoreSort_length V).trans hVcard
  let g : Fin j ↪ ℕ := ⟨fun i => L[i.val]'(by rw [hlen]; exact i.isLt), by
    intro i j e
    exact Fin.ext ((List.Nodup.getElem_inj_iff (scoreSort_nodup V)).mp e)⟩
  have hgm (i : Fin j) : g i ∈ V := scoreSort_mem.mp (List.getElem_mem _)
  have hgn (i : Fin j) : g i ≠ b ∧ g i ≠ a ∧ g i ∈ T := by
    have h := mem_erase.mp (hV (hgm i))
    exact ⟨h.1, (mem_erase.mp h.2).1, (mem_erase.mp h.2).2⟩
  let g' := Fin.Embedding.snoc g (a := b) (by rintro ⟨i,hi⟩; exact (hgn i).1 hi)
  let o := Fin.Embedding.cons g' (a := a) (by
    rintro ⟨i,hi⟩
    refine Fin.lastCases ?_ (fun u => ?_) i hi
    · simpa [g'] using hab.symm
    · intro he
      exact (hgn u).2.1 (by simpa [g'] using he))
  have hm' (i : Fin (j+1)) : g' i ∈ T := by
    refine Fin.lastCases ?_ (fun u => ?_) i
    · simpa [g'] using hb
    · simpa [g'] using (hgn u).2.2
  refine ⟨o, ?_, by simp [o], by simp [o,g'], ?_⟩
  · intro i
    refine Fin.cases ?_ (fun u => ?_) i
    · simpa [o] using ha
    · simpa [o] using hm' u
  · intro i hi hj
    let x : Fin j := ⟨i.val-1, by omega⟩
    let y : Fin j := ⟨i.val, by omega⟩
    have ex : i.castSucc = x.castSucc.succ := by apply Fin.ext; simp [x]; omega
    have ey : i.succ = y.castSucc.succ := by apply Fin.ext; simp [y]
    rw [ex,ey]
    simp only [o, g', Fin.Embedding.coe_cons, Fin.cons_succ, Fin.Embedding.snoc_castSucc]
    exact (scoreSort_sorted V).rel_get_of_lt
      (a := ⟨x.val, by rw [scoreSort_length, hVcard]; exact x.isLt⟩)
      (b := ⟨y.val, by rw [scoreSort_length, hVcard]; exact y.isLt⟩)
      (by change i.val-1 < i.val; omega)

private theorem discard_bound {Y T U : Finset ℕ} (hTY : T ⊆ Y) (hYU : Y ⊆ U)
    (hs : ∀ a ∈ T, ∀ b ∈ Y \ T, profile b ≤ profile a)
    (Q : ℕ → Prop) [DecidablePred Q] (hmono : ∀ a b, profile a ≤ profile b → Q b → Q a)
    (h : (T.filter Q).Nonempty) : (T.filter Q).card + (Y \ T).card ≤ (U.filter Q).card := by
  obtain ⟨a,ha⟩ := h
  have hsub : T.filter Q ∪ (Y \ T) ⊆ U.filter Q := by
    intro b hb
    rcases mem_union.mp hb with hb | hb
    · exact mem_filter.mpr ⟨hYU (hTY (mem_filter.mp hb).1), (mem_filter.mp hb).2⟩
    · exact mem_filter.mpr ⟨hYU (mem_sdiff.mp hb).1,
        hmono _ _ (hs _ (mem_filter.mp ha).1 _ hb) (mem_filter.mp ha).2⟩
  have hd : Disjoint (T.filter Q) (Y \ T) := by
    rw [Finset.disjoint_left]
    exact fun _ hx hy => (mem_sdiff.mp hy).2 (mem_filter.mp hx).1
  exact (card_union_of_disjoint hd) ▸ card_le_card hsub

/-- Every deficient interior gap can be charged to its left endpoint in the sorted order. -/
private theorem gap_count {k : ℕ} (hk : 0 < k) (T : Finset ℕ) (o : Fin (k+1) ↪ ℕ)
    (ho : ∀ i, o i ∈ T) (B : Finset (Fin k)) (Q : ℕ → Prop) [DecidablePred Q]
    (hB : ∀ i ∈ B, Q (o i.castSucc) ∨ Q (o i.succ))
    (hs : ∀ i : Fin k, 0 < i.val → i.val + 1 < k → Q (o i.succ) → Q (o i.castSucc)) :
    (B.Nonempty → (T.filter Q).Nonempty) ∧ B.card ≤ 2*(T.filter Q).card ∧
      B.card ≤ (T.filter Q).card+2 := by
  let L := (univ : Finset (Fin k)).filter (fun i => Q (o i.castSucc))
  let R := (univ : Finset (Fin k)).filter (fun i => Q (o i.succ))
  let E : Finset (Fin k) := {⟨0,hk⟩, ⟨k-1,by omega⟩}
  have hL : L.card ≤ (T.filter Q).card := by
    apply card_le_card_of_injOn (fun i : Fin k => o i.castSucc)
    · exact fun i hi => mem_filter.mpr ⟨ho _, (mem_filter.mp hi).2⟩
    · exact (o.injective.comp (Fin.castSucc_injective k)).injOn
  have hR : R.card ≤ (T.filter Q).card := by
    apply card_le_card_of_injOn (fun i : Fin k => o i.succ)
    · exact fun i hi => mem_filter.mpr ⟨ho _, (mem_filter.mp hi).2⟩
    · exact (o.injective.comp (Fin.succ_injective k)).injOn
  have hLR : B ⊆ L ∪ R := by
    intro i hi
    exact mem_union.mpr ((hB i hi).imp (fun h => mem_filter.mpr ⟨mem_univ _,h⟩)
      (fun h => mem_filter.mpr ⟨mem_univ _,h⟩))
  have hLE : B ⊆ L ∪ E := by
    intro i hi
    by_cases h0 : i.val = 0
    · exact mem_union_right _ (mem_insert.mpr (Or.inl (Fin.ext h0)))
    by_cases hlast : i.val+1 < k
    · have h := (hB i hi).elim id (hs i (by omega) hlast)
      exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩)
    · exact mem_union_right _ (mem_insert_of_mem (mem_singleton.mpr (Fin.ext (by
        change i.val = k-1
        have := i.isLt
        omega))))
  have hE : E.card ≤ 2 := by
    unfold E
    exact (card_insert_le _ _).trans (by simp)
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨i,hi⟩
    rcases hB i hi with h | h
    · exact ⟨_,mem_filter.mpr ⟨ho _,h⟩⟩
    · exact ⟨_,mem_filter.mpr ⟨ho _,h⟩⟩
  · have h := (card_le_card hLR).trans (card_union_le L R)
    omega
  · have h := (card_le_card hLE).trans (card_union_le L E)
    omega

private def evenIndices (n : ℕ) (A : Finset ℕ) := (interval (n/2)).filter (fun x => 2*x ∈ A)

private theorem even_indices_card {n : ℕ} {A : Finset ℕ} (hA : A ⊆ interval n) :
    (evenIndices n A).card = (A.filter (2 ∣ ·)).card := by
  apply card_nbij (fun x => 2*x)
  · intro x hx
    simp only [Finset.mem_coe, evenIndices, mem_filter] at hx ⊢
    exact ⟨hx.2, dvd_mul_right _ _⟩
  · intro x _ y _ h
    change 2*x = 2*y at h
    omega
  · intro a ha
    simp only [Finset.mem_coe, mem_filter] at ha
    obtain ⟨x,rfl⟩ := ha.2
    have hx := mem_Ioc.mp (hA ha.1)
    exact ⟨x, mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,ha.1⟩, rfl⟩

private def gaps {k : ℕ} (o : Fin (k+1) ↪ ℕ) (X : Finset ℕ) (i : Fin k) :=
  X.filter (fun t => (o i.castSucc * o i.succ).Coprime t)

private theorem gap_lower {n N k : ℕ} (hn : 200000 ≤ n) {X : Finset ℕ} (hX : X ⊆ interval N)
    (o : Fin (k+1) ↪ ℕ) (ho : ∀ i, o i ∈ oddRange n) (i : Fin k) :
    ((N : ℚ) - n/90) * (profile (o i.castSucc) * profile (o i.succ)) -
      (((interval N) \ X).card : ℚ) ≤ ((gaps o X i).card : ℚ) := by
  let p := fun t => (o i.castSucc * o i.succ).Coprime t
  let U := (interval N).filter p
  have he : U ∩ X = gaps o X i := by
    ext x
    simp only [U, gaps, p, mem_filter, mem_inter]
    exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h => ⟨⟨hX h.1,h.2⟩,h.1⟩⟩
  have hd : U \ X ⊆ interval N \ X := sdiff_subset_sdiff_left X (filter_subset _ _)
  have hcard := card_sdiff_add_card_inter U X
  rw [he] at hcard
  have hcard' : (U.card : ℚ) = ((U \ X).card : ℚ) + ((gaps o X i).card : ℚ) := by
    exact_mod_cast hcard.symm
  have hh : (((U \ X).card : ℕ) : ℚ) ≤ ((interval N \ X).card : ℚ) := by exact_mod_cast card_le_card hd
  have hu := mem_oddRange.mp (ho i.castSucc)
  have hv := mem_oddRange.mp (ho i.succ)
  have h := coprime_count (N := N) hn hu.1 hv.1 hu.2 hv.2
  change _ ≤ (U.card : ℚ) at h
  linarith

private theorem assemble {A X : Finset ℕ} {k : ℕ} (hk : 0 < k) (o : Fin (k+1) ↪ ℕ)
    (ho : ∀ i, o i ∈ A) (he : (o (Fin.last k)).Coprime (o 0))
    (f : ℕ → ℕ) (hfi : Function.Injective f) (hf : ∀ t ∈ X, f t ∈ A)
    (hdisj : ∀ i t, t ∈ X → o i ≠ f t)
    (hcp : ∀ i t, t ∈ gaps o X i → (o i.castSucc).Coprime (f t) ∧ (f t).Coprime (o i.succ))
    (hh : ∀ j, 0 < j → j ≤ k → ((univ : Finset (Fin k)).filter
      (fun i => (gaps o X i).card < j)).card < j) :
    2*k+1 ∈ (coprimeGraph.induce (A : Set ℕ)).oddCycleLengths := by
  obtain ⟨c,hci,hcm⟩ := ordered_hall (gaps o X) hh
  exact cycle_of_connectors hk o (f ∘ c) o.injective (hfi.comp hci) ho
    (fun i => hf _ (mem_filter.mp (hcm i)).1) (fun i j => hdisj i _ (mem_filter.mp (hcm j)).1) he
    (fun i => hcp i _ (hcm i))

private theorem rank_bound {k j b : ℕ} (hk : 0 < k) (hj : 0 < j)
    {T Y U : Finset ℕ} (o : Fin (k+1) ↪ ℕ) (ho : ∀ i, o i ∈ T) (B : Finset (Fin k))
    (hTY : T ⊆ Y) (hYU : Y ⊆ U) (hb : b = (Y \ T).card)
    (hs : ∀ a ∈ T, ∀ b ∈ Y \ T, profile b ≤ profile a)
    (horder : ∀ i : Fin k, 0 < i.val → i.val + 1 < k → profile (o i.castSucc) ≤ profile (o i.succ))
    (Q : ℕ → Prop) [DecidablePred Q] (hm : ∀ a b, profile a ≤ profile b → Q b → Q a)
    (hB : ∀ i ∈ B, Q (o i.castSucc) ∨ Q (o i.succ))
    (hr : 2*(U.filter Q).card < b+j ∨ (U.filter Q).card + 2 < b+j) : B.card < j := by
  obtain ⟨hn, h₂, h₁⟩ := gap_count hk T o ho B Q hB (fun i hi hj h => hm _ _ (horder i hi hj) h)
  by_contra! h
  have hne : B.Nonempty := card_pos.mp (by omega)
  have hc := discard_bound hTY hYU hs Q hm (hn hne)
  rcases hr with hr | hr <;> omega

private theorem covered_profile {n : ℕ} (hn : 200000 ≤ n) {s : ℚ}
    (hs : (61/125) * (n : ℚ) / 25 < s) (hhi : s ≤ (11/24) * (n : ℚ)) :
    ∃ y : ℚ, 0 ≤ y ∧ s ≤ (61/125) * (n : ℚ) * y^2 ∧
      (((oddRange n).filter (fun v => profile v < y)).card : ℚ) + 2 < s := by
  let c : ℚ := (61/125) * (n : ℚ)
  let t := s/c
  have hn' : (200000 : ℚ) ≤ n := by exact_mod_cast hn
  have hc : 0 < c := by dsimp [c]; positivity
  have hct : t*c = s := div_mul_cancel₀ _ hc.ne'
  have hlo : (1/25 : ℚ) < t := (lt_div_iff₀ hc).mpr (by dsimp [c]; linarith)
  have hmax : t ≤ (970/1000 : ℚ)^2 := (div_le_iff₀ hc).mpr (by dsimp [c]; norm_num; linarith)
  have pick {a y : ℚ} (ha : a^2 ≤ t) (hy0 : 0 ≤ y) (hy : t ≤ y^2)
      (hb : distributionBound y ≤ (61/125)*a^2 - 1/1000) :
      ∃ y : ℚ, 0 ≤ y ∧ s ≤ c*y^2 ∧
        (((oddRange n).filter (fun v => profile v < y)).card : ℚ) + 2 < s := by
    have hl := mul_le_mul_of_nonneg_right ha hc.le
    have hu := mul_le_mul_of_nonneg_right hy hc.le
    have hr := rough_card hn y
    have hd := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (n : ℚ))
    refine ⟨y,hy0,by linarith only [hu,hct],?_⟩
    dsimp [c] at hl hct
    nlinarith only [hr,hl,hct,hd,hn']
  by_cases h315 : t ≤ (315/1000 : ℚ)^2
  · exact pick (a := 200/1000) (by norm_num at hlo ⊢; linarith) (by norm_num) h315 distribution_315
  by_cases h498 : t ≤ (498/1000 : ℚ)^2
  · exact pick (a := 315/1000) (by norm_num at h315 ⊢; linarith) (by norm_num) h498 distribution_498
  by_cases h614 : t ≤ (614/1000 : ℚ)^2
  · exact pick (a := 498/1000) (by norm_num at h498 ⊢; linarith) (by norm_num) h614 distribution_614
  by_cases h651 : t ≤ (651/1000 : ℚ)^2
  · exact pick (a := 614/1000) (by norm_num at h614 ⊢; linarith) (by norm_num) h651 distribution_651
  by_cases h671 : t ≤ (671/1000 : ℚ)^2
  · exact pick (a := 651/1000) (by norm_num at h651 ⊢; linarith) (by norm_num) h671 distribution_671
  by_cases h715 : t ≤ (715/1000 : ℚ)^2
  · exact pick (a := 671/1000) (by norm_num at h671 ⊢; linarith) (by norm_num) h715 distribution_715
  by_cases h771 : t ≤ (771/1000 : ℚ)^2
  · exact pick (a := 715/1000) (by norm_num at h715 ⊢; linarith) (by norm_num) h771 distribution_771
  by_cases h823 : t ≤ (823/1000 : ℚ)^2
  · exact pick (a := 771/1000) (by norm_num at h771 ⊢; linarith) (by norm_num) h823 distribution_823
  by_cases h882 : t ≤ (882/1000 : ℚ)^2
  · exact pick (a := 823/1000) (by norm_num at h823 ⊢; linarith) (by norm_num) h882 distribution_882
  by_cases h944 : t ≤ (944/1000 : ℚ)^2
  · exact pick (a := 882/1000) (by norm_num at h882 ⊢; linarith) (by norm_num) h944 distribution_944
  by_cases h969 : t ≤ (969/1000 : ℚ)^2
  · exact pick (a := 944/1000) (by norm_num at h944 ⊢; linarith) (by norm_num) h969 distribution_969
  exact pick (a := 969/1000) (by norm_num at h969 ⊢; linarith) (by norm_num) hmax distribution_970

/-- Missing even vertices give an equal surplus of odd vertices available for discarding. -/
private theorem long_cycle {n k : ℕ} {A : Finset ℕ} (hn : 200000 ≤ n) (hA : A ⊆ interval n)
    (hc : A.card = n/2+n/3-n/6+1) (hk : 3 ≤ k) (hkn : 6*k ≤ n) :
    2*k+1 ∈ (coprimeGraph.induce (A : Set ℕ)).oddCycleLengths := by
  let Y := A ∩ oddRange n
  let X := evenIndices n A
  let b := n/2-X.card
  let M := n/3-n/6+1
  have hX : X ⊆ interval (n/2) := filter_subset _ _
  have hXmiss : ((interval (n/2)) \ X).card = b := by
    rw [card_sdiff_of_subset hX, Nat.card_Ioc, Nat.sub_zero]
  have hY : Y.card = M+b := by
    have hsplit := card_filter_add_card_filter_not (s := A) (2 ∣ ·)
    rw [← even_indices_card hA] at hsplit
    have he : A.filter (¬ 2 ∣ ·) = Y := by
      ext a
      simp only [Y, mem_filter, mem_inter, mem_oddRange]
      constructor
      · rintro ⟨ha, hp⟩
        exact ⟨ha,hA ha,hp⟩
      · exact fun h => ⟨h.1,h.2.2⟩
    rw [he] at hsplit
    have hx := card_le_card hX
    rw [Nat.card_Ioc, Nat.sub_zero] at hx
    dsimp [M,b,X] at *
    omega
  obtain ⟨T,hTY,hT,hsm⟩ := select_smooth Y (m := M) (by omega)
  have hTodd : T ⊆ oddRange n := hTY.trans inter_subset_right
  have hTA : T ⊆ A := hTY.trans inter_subset_left
  have hdel : (Y \ T).card = b := by rw [card_sdiff_of_subset hTY, hY,hT]; omega
  have hkm : k+1 ≤ T.card := by dsimp [M] at hT; omega
  obtain ⟨a,ha,z,hz,haz,hazc⟩ := odd_endpoints hTodd hT (by omega)
  obtain ⟨o,ho,ho₀,ho₁,hor⟩ := skeleton (by omega : 0 < k) hkm ha hz haz
  have hends : (o (Fin.last k)).Coprime (o 0) := by rw [ho₀,ho₁]; exact hazc.symm
  have hno (i : Fin (k+1)) : ¬ 2 ∣ o i := (mem_oddRange.mp (hTodd (ho i))).2
  have hn' : (200000 : ℚ) ≤ n := by exact_mod_cast hn
  by_cases hb : (b : ℚ) ≤ (7/24) * (n : ℚ)
  · apply assemble (X := X) (by omega) o (fun i => hTA (ho i)) hends (fun t => 2*t)
      (by intro a b h; change 2*a = 2*b at h; omega) (fun t ht => (mem_filter.mp ht).2)
    · intro i t ht he
      exact hno i (he ▸ dvd_mul_right 2 t)
    · intro i t ht
      obtain ⟨hu,hv⟩ := Nat.coprime_mul_iff_left.mp (mem_filter.mp ht).2
      have h₂ (j : Fin (k+1)) : (o j).Coprime 2 :=
        (Nat.prime_two.coprime_iff_not_dvd.mpr (hno j)).symm
      exact ⟨Nat.coprime_mul_iff_right.mpr ⟨h₂ _,hu⟩,
        (Nat.coprime_mul_iff_right.mpr ⟨h₂ _,hv⟩).symm⟩
    · intro j hj hjk
      let B := (univ : Finset (Fin k)).filter (fun i => (gaps o X i).card < j)
      let s : ℚ := (b : ℚ) + j
      let c : ℚ := (61/125) * (n : ℚ)
      have hc0 : 0 < c := by dsimp [c]; positivity
      have hs0 : 0 < s := add_pos_of_nonneg_of_pos (by positivity) (by exact_mod_cast hj)
      have hj' : 6 * (j : ℚ) ≤ n := by exact_mod_cast (show 6*j ≤ n by omega)
      have hcoef : c ≤ ((n/2 : ℕ) : ℚ) - (n : ℚ)/90 := by
        have he : (n : ℚ) ≤ 2*((n/2 : ℕ) : ℚ)+1 := by exact_mod_cast (show n ≤ 2*(n/2)+1 by omega)
        dsimp [c]
        linarith
      have ht (i : Fin k) (hi : i ∈ B) :
          c * (profile (o i.castSucc) * profile (o i.succ)) < s := by
        have he := gap_lower hn hX o (fun i => hTodd (ho i)) i
        rw [hXmiss] at he
        have hp := mul_nonneg (profile_nonneg (o i.castSucc)) (profile_nonneg (o i.succ))
        have hle := mul_le_mul_of_nonneg_right hcoef hp
        have hl : ((gaps o X i).card : ℚ) < j := by exact_mod_cast (mem_filter.mp hi).2
        dsimp [s]
        linarith
      by_cases hsmall : s ≤ c/25
      · let Q := fun v : ℕ => profile v ^ 2 < s/c
        have hmono (a b : ℕ) (hab : profile a ≤ profile b) (h : Q b) : Q a :=
          (pow_le_pow_left₀ (profile_nonneg a) hab 2).trans_lt h
        apply rank_bound (b := b) (U := oddRange n) (by omega) hj o ho B hTY
          inter_subset_right hdel.symm hsm hor Q hmono
        · intro i hi
          by_contra! h
          simp only [Q, not_lt] at h
          have hs' : 0 ≤ s/c := (div_pos hs0 hc0).le
          have hm := mul_le_mul h.1 h.2 hs' (sq_nonneg _)
          have hmul : s/c ≤ profile (o i.castSucc) * profile (o i.succ) := by
            apply le_of_sq_le_sq _ (mul_nonneg (profile_nonneg _) (profile_nonneg _))
            nlinarith only [hm]
          exact (ht i hi).not_ge ((div_le_iff₀ hc0).mp hmul |>.trans_eq (mul_comm _ _))
        · left
          have hR := rough_moment n (s/c)
          have hs' : s/c ≤ 1/25 := (div_le_iff₀ hc0).mpr (by linarith)
          have he : (s/c)^2 ≤ (s/c) / 25 := by nlinarith [mul_le_mul_of_nonneg_right hs' (div_pos hs0 hc0).le]
          have hn0 : (0 : ℚ) ≤ n := by positivity
          have heq : c * (s / c) = s := by field_simp
          have hmul : 12 * (n : ℚ) * (s/c)^2 ≤ 12 * (n : ℚ) * ((s/c)/25) :=
            mul_le_mul_of_nonneg_left he (by positivity)
          have hh : 2 * (((oddRange n).filter Q).card : ℚ) < (b : ℚ)+j := by
            change 2 * (((oddRange n).filter Q).card : ℚ) < s
            have hh' : 12 * (n : ℚ) * ((s/c)/25) = (60/61) * s := by
              dsimp [c] at heq
              nlinarith only [heq]
            rw [hh'] at hmul
            change (((oddRange n).filter Q).card : ℚ) ≤ _ at hR
            linarith
          exact_mod_cast hh
      · obtain ⟨y,hy,hcut,hR⟩ := covered_profile hn (s := s) (by simpa [c] using lt_of_not_ge hsmall)
          (by dsimp [s]; linarith)
        let Q := fun v : ℕ => profile v < y
        apply rank_bound (b := b) (U := oddRange n) (by omega) hj o ho B hTY inter_subset_right hdel.symm hsm hor Q
          (fun a b hab h => hab.trans_lt h)
        · intro i hi
          by_contra! h
          simp only [Q, not_lt] at h
          have he := mul_le_mul h.1 h.2 hy (profile_nonneg _)
          have hh := mul_le_mul_of_nonneg_left he hc0.le
          apply (ht i hi).not_ge
          change s ≤ c * y^2 at hcut
          exact hcut.trans (by simpa [pow_two] using hh)
        · right
          change (((oddRange n).filter Q).card : ℚ) + 2 < (b : ℚ) + j at hR
          exact_mod_cast hR
  · let O := (univ : Finset (Fin (k+1))).map o
    let R := A \ O
    have hO : O ⊆ A := by intro x hx; obtain ⟨i,_,rfl⟩ := mem_map.mp hx; exact hTA (ho i)
    have hOcard : O.card = k+1 := by simp [O]
    have hR : R ⊆ interval n := fun x hx => hA (mem_sdiff.mp hx).1
    have hmiss : ((interval n) \ R).card ≤ n/3+k+3 := by
      rw [card_sdiff_of_subset hR, Nat.card_Ioc, Nat.sub_zero,
        show R.card = A.card-O.card from card_sdiff_of_subset hO, hOcard]
      omega
    have hbest (i : Fin (k+1)) : 33/40 ≤ profile (o i) := by
      by_contra! h
      let Q := fun v : ℕ => profile v < 33/40
      have hc' := discard_bound hTY (show Y ⊆ oddRange n from inter_subset_right) hsm Q
        (fun a b hab h => hab.trans_lt h) ⟨_,mem_filter.mpr ⟨ho i,h⟩⟩
      rw [hdel] at hc'
      have hR' := (rough_card hn (33/40)).trans (mul_le_mul_of_nonneg_left resource_certificate (by positivity))
      have hle : (b : ℚ) ≤ ((oddRange n).filter Q).card := by exact_mod_cast (show b ≤ _ by omega)
      rw [mul_comm (n : ℚ)] at hR'
      exact hb (hle.trans hR')
    apply assemble (X := R) (by omega) o (fun i => hTA (ho i)) hends id Function.injective_id
      (fun t ht => (mem_sdiff.mp ht).1)
    · intro i t ht h
      exact (mem_sdiff.mp ht).2 (mem_map.mpr ⟨i,mem_univ _,h⟩)
    · intro i t ht
      obtain ⟨hu,hv⟩ := Nat.coprime_mul_iff_left.mp (mem_filter.mp ht).2
      exact ⟨hu,hv.symm⟩
    · intro j hj hjk
      have hgood (i : Fin k) : k ≤ (gaps o R i).card := by
        have he := gap_lower hn hR o (fun i => hTodd (ho i)) i
        have hp := mul_le_mul (hbest i.castSucc) (hbest i.succ)
          (by norm_num : (0 : ℚ) ≤ 33/40) (profile_nonneg _)
        have hprod := mul_le_mul_of_nonneg_left hp (by linarith : 0 ≤ (n : ℚ) - n/90)
        have hkn' : 6 * (k : ℚ) ≤ n := by exact_mod_cast hkn
        have hm : (((interval n \ R).card : ℕ) : ℚ) ≤ (n : ℚ)/3 + k + 3 := by
          have he' : (((interval n \ R).card : ℕ) : ℚ) ≤ ((n/3 : ℕ) : ℚ) + k + 3 := by exact_mod_cast hmiss
          have hd : ((n/3 : ℕ) : ℚ) ≤ (n : ℚ)/3 := by
            apply (le_div_iff₀ (by norm_num)).mpr
            exact_mod_cast (show n/3*3≤n by omega)
          linarith
        have hh : (k : ℚ) ≤ (gaps o R i).card := by linarith
        exact_mod_cast hh
      have hzero : (univ : Finset (Fin k)).filter (fun i => (gaps o R i).card < j) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro i hi
        exact (mem_filter.mp hi).2.not_ge (hjk.trans (hgood i))
      simpa [hzero] using hj

end OMA.Erdos883Large

theorem OMA.solution : OMA.R_Erdos883_erdos_883_parts_i_R1.H2 := by
  intro n hn A hA hcard k hk hkn _ _
  apply OMA.Erdos883Large.long_cycle hn _ hcard hk hkn
  intro x hx
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp (hA hx)
  exact mem_Ioc.mpr ⟨by omega,h₂⟩
