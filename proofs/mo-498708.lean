import OMAStatements.S_mo_498708
import Mathlib

open Finset
open scoped Pointwise

section
variable {p : ℕ} [Fact p.Prime]

private def vec3 (p : ℕ) (i : ZMod p) : Fin 3 → ZMod p := ![1, i, i ^ 2]

private lemma vec3_smul_inj (i : ZMod p) : Function.Injective (fun g : ZMod p => g • vec3 p i) := by
  intro g₁ g₂ h
  have h0 := congr_fun h 0
  simpa [vec3] using h0

-- Section 1: Lagrange dual
private noncomputable def lagrangeBasis (p : ℕ) (i : ZMod p) : Polynomial (ZMod p) :=
  -(∑ m ∈ Finset.range p, Polynomial.C (i ^ (p - 1 - m)) * Polynomial.X ^ m - 1)

private lemma lagrangeBasis_eval_self (i : ZMod p) : (lagrangeBasis p i).eval i = 1 := by
  simp only [lagrangeBasis, Polynomial.eval_neg, Polynomial.eval_sub, Polynomial.eval_one,
    Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X]
  have hterm : ∀ m ∈ Finset.range p, i ^ (p - 1 - m) * i ^ m = i ^ (p - 1) := by
    intro m hm
    rw [mem_range] at hm
    rw [← pow_add, Nat.sub_add_cancel (Nat.le_sub_one_of_lt hm)]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ZMod.natCast_self, zero_mul, zero_sub, neg_neg]

private lemma geom_sum_sub_pow (x i : ZMod p) :
    ∀ n : ℕ, 0 < n → (x - i) * ∑ m ∈ Finset.range n, i ^ (n - 1 - m) * x ^ m = x ^ n - i ^ n
  | 0, h => absurd h (Nat.lt_irrefl 0)
  | 1, _ => by simp
  | n + 2, _ => by
    have ih := geom_sum_sub_pow x i (n + 1) (Nat.succ_pos n)
    rw [Finset.sum_range_succ]
    have h0 : n + 2 - 1 - (n + 1) = 0 := by omega
    rw [h0, pow_zero, one_mul]
    have hterm : ∀ m ∈ Finset.range (n + 1), i ^ (n + 2 - 1 - m) * x ^ m =
        i * (i ^ (n + 1 - 1 - m) * x ^ m) := by
      intro m hm
      rw [mem_range] at hm
      have heq : n + 2 - 1 - m = (n + 1 - 1 - m) + 1 := by omega
      rw [heq, pow_succ', mul_assoc]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, mul_add]
    have key : (x - i) * (i * ∑ m ∈ Finset.range (n + 1), i ^ (n + 1 - 1 - m) * x ^ m) =
        i * ((x - i) * ∑ m ∈ Finset.range (n + 1), i ^ (n + 1 - 1 - m) * x ^ m) := by ring
    rw [key, ih]
    ring

private lemma lagrangeBasis_eval_ne {i x : ZMod p} (hxi : x ≠ i) :
    (lagrangeBasis p i).eval x = 0 := by
  have hne : x - i ≠ 0 := sub_ne_zero.mpr hxi
  apply mul_left_cancel₀ hne
  rw [mul_zero]
  simp only [lagrangeBasis, Polynomial.eval_neg, Polynomial.eval_sub, Polynomial.eval_one,
    Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X]
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have h1 := geom_sum_sub_pow x i p hp_pos
  have h2 : (x - i) * -(∑ m ∈ Finset.range p, i ^ (p - 1 - m) * x ^ m - 1) =
      -((x - i) * ∑ m ∈ Finset.range p, i ^ (p - 1 - m) * x ^ m - (x - i)) := by ring
  rw [h2, h1, ZMod.pow_card, ZMod.pow_card]
  ring

private lemma lagrangeBasis_coeff {i : ZMod p} {m : ℕ} (hm1 : 1 ≤ m) :
    (lagrangeBasis p i).coeff m = if m < p then -(i ^ (p - 1 - m)) else 0 := by
  simp only [lagrangeBasis, Polynomial.coeff_neg, Polynomial.coeff_sub, Polynomial.coeff_one,
    Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  have hm0 : m ≠ 0 := Nat.pos_iff_ne_zero.mp hm1
  simp only [hm0, ↓reduceIte, sub_zero]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_range]
  split_ifs <;> simp

private lemma lagrange_poly_of_sum_eq_zero (hp4 : 4 ≤ p) (forbidden : ZMod p → Finset (ZMod p))
    (g : ZMod p → ZMod p) (hgA : ∀ i, g i ∉ forbidden i)
    (hsum : ∑ i : ZMod p, g i • vec3 p i = 0) :
    ∃ f : Polynomial (ZMod p), f.natDegree ≤ p - 4 ∧ ∀ i, f.eval i ∉ forbidden i := by
  let f : Polynomial (ZMod p) := ∑ i : ZMod p, Polynomial.C (g i) * lagrangeBasis p i
  refine ⟨f, (Polynomial.natDegree_le_iff_coeff_eq_zero).mpr fun m hm => ?_, fun x => ?_⟩
  · have hm' : p - 3 ≤ m := by omega
    have hm1 : 1 ≤ m := by omega
    simp only [f, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, lagrangeBasis_coeff hm1]
    split_ifs with hmp
    · have hsub : p - 1 - m < 3 := by omega
      have hcoord : ∀ j : Fin 3, ∑ i : ZMod p, g i * vec3 p i j = 0 := fun j => by
        have := congr_fun hsum j
        simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
      have hk : ∑ i : ZMod p, g i * i ^ (p - 1 - m) = 0 := by
        rcases eq_or_lt_of_le (Nat.le_of_lt_succ hsub) with h2 | hlt2
        · have h2' : p - 1 - m = 2 := by omega
          simp only [h2']
          simpa [vec3] using hcoord 2
        · rcases eq_or_lt_of_le (Nat.le_of_lt_succ hlt2) with h1 | hlt1
          · have h1' : p - 1 - m = 1 := by omega
            simp only [h1', pow_one]
            simpa [vec3] using hcoord 1
          · have h0' : p - 1 - m = 0 := by omega
            simp only [h0', pow_zero]
            simpa [vec3] using hcoord 0
      simp_rw [mul_neg, Finset.sum_neg_distrib, neg_eq_zero]
      exact hk
    · simp
  · have heval : f.eval x = g x := by
      simp only [f, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
      rw [Finset.sum_eq_single x]
      · rw [lagrangeBasis_eval_self, mul_one]
      · intro i _ hix
        rw [lagrangeBasis_eval_ne hix.symm, mul_zero]
      · intro hx; exact absurd (mem_univ x) hx
    rw [heval]
    exact hgA x

-- Section 2: Sumsets & Fiber Decomposition
private lemma mem_finset_sum_T (T : ZMod p → Finset (Fin 3 → ZMod p))
    {I : Finset (ZMod p)} {x : Fin 3 → ZMod p} :
    x ∈ I.sum T ↔ ∃ g : ZMod p → (Fin 3 → ZMod p), (∀ i ∈ I, g i ∈ T i) ∧ ∑ i ∈ I, g i = x := by
  induction I using Finset.induction_on generalizing x with
  | empty =>
    simp only [Finset.sum_empty, notMem_empty, false_implies, implies_true, true_and, exists_const]
    exact Finset.mem_singleton.trans eq_comm
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.mem_add]
    constructor
    · rintro ⟨ta, hta, ts, hts, rfl⟩
      obtain ⟨g, hg, rfl⟩ := ih.mp hts
      refine ⟨Function.update g a ta, fun i hi => ?_, ?_⟩
      · rcases Finset.mem_insert.mp hi with rfl | his
        · simp [hta]
        · rw [Function.update_of_ne (ne_of_mem_of_not_mem his ha)]
          exact hg i his
      · rw [Finset.sum_insert ha, Function.update_self]
        congr 1
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Function.update_of_ne (ne_of_mem_of_not_mem hi ha)]
    · rintro ⟨g, hg, rfl⟩
      refine ⟨g a, hg a (Finset.mem_insert_self a s), ∑ i ∈ s, g i, ?_, (Finset.sum_insert ha).symm⟩
      exact ih.mpr ⟨g, fun i hi => hg i (Finset.mem_insert_of_mem hi), rfl⟩

private lemma vandermonde3_inj {i₁ i₂ i₃ : ZMod p}
    (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h23 : i₂ ≠ i₃) :
    Function.Injective (fun c : ZMod p × ZMod p × ZMod p =>
      c.1 • vec3 p i₁ + c.2.1 • vec3 p i₂ + c.2.2 • vec3 p i₃) := by
  intro ⟨a₁, a₂, a₃⟩ ⟨b₁, b₂, b₃⟩ h
  dsimp only at h
  have hdiff : (a₁ - b₁) • vec3 p i₁ + (a₂ - b₂) • vec3 p i₂ + (a₃ - b₃) • vec3 p i₃ = 0 := by
    simp only [sub_smul]
    rw [show a₁ • vec3 p i₁ - b₁ • vec3 p i₁ + (a₂ • vec3 p i₂ - b₂ • vec3 p i₂) +
        (a₃ • vec3 p i₃ - b₃ • vec3 p i₃) =
        (a₁ • vec3 p i₁ + a₂ • vec3 p i₂ + a₃ • vec3 p i₃) -
        (b₁ • vec3 p i₁ + b₂ • vec3 p i₂ + b₃ • vec3 p i₃) by abel, h, sub_self]
  have h0 : (a₁ - b₁) + (a₂ - b₂) + (a₃ - b₃) = 0 := by
    have := congr_fun hdiff 0; simpa [vec3] using this
  have h1 : (a₁ - b₁) * i₁ + (a₂ - b₂) * i₂ + (a₃ - b₃) * i₃ = 0 := by
    have := congr_fun hdiff 1; simpa [vec3] using this
  have h2 : (a₁ - b₁) * i₁ ^ 2 + (a₂ - b₂) * i₂ ^ 2 + (a₃ - b₃) * i₃ ^ 2 = 0 := by
    have := congr_fun hdiff 2; simpa [vec3] using this
  have hc3 : (a₃ - b₃) * (i₃ - i₁) * (i₃ - i₂) = 0 := by
    linear_combination h2 - (i₁ + i₂) * h1 + i₁ * i₂ * h0
  have hc2 : (a₂ - b₂) * (i₂ - i₁) * (i₂ - i₃) = 0 := by
    linear_combination h2 - (i₁ + i₃) * h1 + i₁ * i₃ * h0
  have hc1 : (a₁ - b₁) * (i₁ - i₂) * (i₁ - i₃) = 0 := by
    linear_combination h2 - (i₂ + i₃) * h1 + i₂ * i₃ * h0
  have e3 : a₃ = b₃ := sub_eq_zero.mp ((mul_eq_zero.mp hc3).resolve_right (sub_ne_zero.mpr h23.symm) |>
    fun h => (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr h13.symm))
  have e2 : a₂ = b₂ := sub_eq_zero.mp ((mul_eq_zero.mp hc2).resolve_right (sub_ne_zero.mpr h23) |>
    fun h => (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr h12.symm))
  have e1 : a₁ = b₁ := sub_eq_zero.mp ((mul_eq_zero.mp hc1).resolve_right (sub_ne_zero.mpr h13) |>
    fun h => (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr h12))
  simp [e1, e2, e3]

private def proj (p : ℕ) (i : ZMod p) (x : Fin 3 → ZMod p) : ZMod p × ZMod p :=
  (x 1 - x 0 * i, x 2 - x 0 * i ^ 2)

private def lift (p : ℕ) (i : ZMod p) (t : ZMod p) (y : ZMod p × ZMod p) : Fin 3 → ZMod p :=
  ![t, y.1 + t * i, y.2 + t * i ^ 2]

private lemma lift_proj (i : ZMod p) (x : Fin 3 → ZMod p) :
    lift p i (x 0) (proj p i x) = x := by
  ext j; fin_cases j <;> simp [lift, proj]

private lemma proj_lift (i t : ZMod p) (y : ZMod p × ZMod p) :
    proj p i (lift p i t y) = y := by
  rcases y with ⟨y₁, y₂⟩; simp [lift, proj]

private lemma lift_add_smul (i t b : ZMod p) (y : ZMod p × ZMod p) :
    lift p i t y + b • vec3 p i = lift p i (t + b) y := by
  ext j; fin_cases j <;> simp [lift, vec3] <;> ring

private lemma proj_add_smul (i b : ZMod p) (x : Fin 3 → ZMod p) :
    proj p i (x + b • vec3 p i) = proj p i x := by
  ext <;> simp [proj, vec3] <;> ring

private lemma sub_eq_smul_iff (i : ZMod p) (a₁ a₂ : Fin 3 → ZMod p) :
    (∃ t : ZMod p, t ≠ 0 ∧ a₁ - a₂ = t • vec3 p i) ↔ proj p i a₁ = proj p i a₂ ∧ a₁ 0 ≠ a₂ 0 := by
  constructor
  · rintro ⟨t, ht, h⟩
    have ha : a₁ = a₂ + t • vec3 p i := by rw [add_comm]; exact sub_eq_iff_eq_add.mp h
    rw [ha, proj_add_smul]
    refine ⟨rfl, ?_⟩
    simp [vec3, ht]
  · rintro ⟨hpj, h0⟩
    refine ⟨a₁ 0 - a₂ 0, sub_ne_zero.mpr h0, ?_⟩
    ext j
    have h1 : a₁ 1 - a₁ 0 * i = a₂ 1 - a₂ 0 * i := congr_arg Prod.fst hpj
    have h2 : a₁ 2 - a₁ 0 * i ^ 2 = a₂ 2 - a₂ 0 * i ^ 2 := congr_arg Prod.snd hpj
    fin_cases j
    · change a₁ 0 - a₂ 0 = (a₁ 0 - a₂ 0) * 1
      ring
    · change a₁ 1 - a₂ 1 = (a₁ 0 - a₂ 0) * i
      linear_combination h1
    · change a₁ 2 - a₂ 2 = (a₁ 0 - a₂ 0) * i ^ 2
      linear_combination h2

private def fib (p : ℕ) [Fact p.Prime] (i : ZMod p) (S : Finset (Fin 3 → ZMod p))
    (y : ZMod p × ZMod p) : Finset (ZMod p) :=
  (Finset.univ : Finset (ZMod p)).filter (fun t => lift p i t y ∈ S)

private lemma card_eq_sum_fib (i : ZMod p) (S : Finset (Fin 3 → ZMod p)) :
    S.card = ∑ y : ZMod p × ZMod p, (fib p i S y).card := by
  symm
  simp only [fib, Finset.card_filter]
  rw [← Fintype.sum_prod_type_right']
  have hbij : (∑ x : ZMod p × (ZMod p × ZMod p), if lift p i x.1 x.2 ∈ S then (1 : ℕ) else 0) =
      ∑ x : Fin 3 → ZMod p, if x ∈ S then (1 : ℕ) else 0 := by
    refine Fintype.sum_equiv (⟨fun ty => lift p i ty.1 ty.2, fun x => (x 0, proj p i x),
      fun ⟨t, y⟩ => Prod.ext (by simp [lift]) (proj_lift i t y), fun x => lift_proj i x⟩) _ _ (fun _ => rfl)
  rw [hbij, ← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

private lemma fib_add_T (i : ZMod p) (S : Finset (Fin 3 → ZMod p)) (Ai : Finset (ZMod p))
    (y : ZMod p × ZMod p) :
    fib p i (S + Ai.image (fun g => g • vec3 p i)) y = fib p i S y + Ai := by
  ext u
  simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_add, Finset.mem_image]
  constructor
  · rintro ⟨a, ha, v, ⟨b, hb, rfl⟩, hab⟩
    have hp : proj p i a = y := by
      have := congr_arg (proj p i) hab
      rw [proj_add_smul, proj_lift] at this
      exact this
    have hu : a 0 + b = u := by
      have := congr_fun hab 0
      simpa [vec3, lift] using this
    refine ⟨a 0, ?_, b, hb, hu⟩
    rw [← hp, lift_proj]
    exact ha
  · rintro ⟨t, ht, b, hb, rfl⟩
    exact ⟨lift p i t y, ht, b • vec3 p i, ⟨b, hb, rfl⟩, lift_add_smul i t b y⟩

private lemma cauchy_davenport_fib (i : ZMod p) (S : Finset (Fin 3 → ZMod p))
    (Ai : Finset (ZMod p)) (hAi : Ai.card = 3) (y : ZMod p × ZMod p) :
    let n := (fib p i S y).card
    n + (if n = 0 then 0 else min 2 (p - n)) ≤ (fib p i (S + Ai.image (fun g => g • vec3 p i)) y).card := by
  intro n
  rw [fib_add_T]
  by_cases hn : n = 0
  · simp only [hn, ↓reduceIte, zero_add]
    exact Nat.zero_le _
  · simp only [hn, ↓reduceIte]
    have hne : (fib p i S y).Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hn)
    have hAne : Ai.Nonempty := Finset.card_pos.mp (by omega)
    have hcd := ZMod.cauchy_davenport (Fact.out : p.Prime) hne hAne
    rw [hAi] at hcd
    have hle : n ≤ p := by
      simpa [ZMod.card] using (Finset.card_le_univ (fib p i S y))
    omega

-- Section 3: Fourier Bound
private noncomputable def psi (p : ℕ) [Fact p.Prime] (ξ x : Fin 3 → ZMod p) : ℂ :=
  ZMod.stdAddChar (∑ j : Fin 3, ξ j * x j)

private lemma psi_add (ξ x y : Fin 3 → ZMod p) :
    psi p ξ (x + y) = psi p ξ x * psi p ξ y := by
  simp only [psi, Pi.add_apply, mul_add, Finset.sum_add_distrib, AddChar.map_add_eq_mul]

private lemma psi_neg (ξ x : Fin 3 → ZMod p) :
    psi p ξ (-x) = starRingEnd ℂ (psi p ξ x) := by
  simp only [psi, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
  have hrc : 0 < ringChar (ZMod p) := by
    rw [ZMod.ringChar_zmod_n]
    exact (Fact.out : p.Prime).pos
  rw [AddChar.starComp_apply hrc, AddChar.inv_apply']
  exact eq_inv_of_mul_eq_one_left (by rw [← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one])

private lemma psi_sub (ξ x y : Fin 3 → ZMod p) :
    psi p ξ (x - y) = psi p ξ x * starRingEnd ℂ (psi p ξ y) := by
  rw [sub_eq_add_neg, psi_add, psi_neg]

private lemma sum_psi (x : Fin 3 → ZMod p) :
    ∑ ξ : Fin 3 → ZMod p, psi p ξ x = if x = 0 then (p ^ 3 : ℂ) else 0 := by
  let heq : (Fin 3 → ZMod p) ≃ ZMod p × ZMod p × ZMod p :=
    ⟨fun ξ => (ξ 0, ξ 1, ξ 2), fun t => ![t.1, t.2.1, t.2.2],
      fun ξ => by ext j; fin_cases j <;> rfl, fun ⟨a, b, c⟩ => rfl⟩
  have h1 : ∀ ξ : Fin 3 → ZMod p,
      psi p ξ x = ZMod.stdAddChar (ξ 0 * x 0) * ZMod.stdAddChar (ξ 1 * x 1) * ZMod.stdAddChar (ξ 2 * x 2) := by
    intro ξ
    simp only [psi, Fin.sum_univ_three, AddChar.map_add_eq_mul]
  simp_rw [h1]
  rw [Fintype.sum_equiv heq (fun ξ => ZMod.stdAddChar (ξ 0 * x 0) * ZMod.stdAddChar (ξ 1 * x 1) * ZMod.stdAddChar (ξ 2 * x 2))
    (fun t => ZMod.stdAddChar (t.1 * x 0) * ZMod.stdAddChar (t.2.1 * x 1) * ZMod.stdAddChar (t.2.2 * x 2))
    (fun _ => rfl)]
  simp only [Fintype.sum_prod_type]
  have hfac : (∑ a : ZMod p, ∑ b : ZMod p, ∑ c : ZMod p,
        ZMod.stdAddChar (a * x 0) * ZMod.stdAddChar (b * x 1) * ZMod.stdAddChar (c * x 2)) =
      (∑ a : ZMod p, ZMod.stdAddChar (a * x 0)) *
      (∑ b : ZMod p, ZMod.stdAddChar (b * x 1)) *
      (∑ c : ZMod p, ZMod.stdAddChar (c * x 2)) := by
    symm
    calc ((∑ a : ZMod p, ZMod.stdAddChar (a * x 0)) * ∑ b : ZMod p, ZMod.stdAddChar (b * x 1)) *
          ∑ c : ZMod p, ZMod.stdAddChar (c * x 2)
        = (∑ a : ZMod p, ∑ b : ZMod p, ZMod.stdAddChar (a * x 0) * ZMod.stdAddChar (b * x 1)) *
            ∑ c : ZMod p, ZMod.stdAddChar (c * x 2) := by
          congr 1
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun a _ => Finset.mul_sum ..
      _ = ∑ a : ZMod p, ∑ b : ZMod p, ∑ c : ZMod p,
            ZMod.stdAddChar (a * x 0) * ZMod.stdAddChar (b * x 1) * ZMod.stdAddChar (c * x 2) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun b _ => Finset.mul_sum ..
  rw [hfac]
  have hp := ZMod.isPrimitive_stdAddChar p
  rw [AddChar.sum_mulShift (x 0) hp, AddChar.sum_mulShift (x 1) hp, AddChar.sum_mulShift (x 2) hp]
  simp only [ZMod.card]
  by_cases h0 : x 0 = 0 <;> by_cases h1 : x 1 = 0 <;> by_cases h2 : x 2 = 0
  · have hx : x = 0 := by ext j; fin_cases j <;> simp [*]
    simp [hx]; ring
  · have hx : x ≠ 0 := fun h => h2 (by simp [h])
    simp [h0, h1, h2, hx]
  · have hx : x ≠ 0 := fun h => h1 (by simp [h])
    simp [h0, h1, h2, hx]
  · have hx : x ≠ 0 := fun h => h1 (by simp [h])
    simp [h0, h1, h2, hx]
  · have hx : x ≠ 0 := fun h => h0 (by simp [h])
    simp [h0, h1, h2, hx]
  · have hx : x ≠ 0 := fun h => h0 (by simp [h])
    simp [h0, h1, h2, hx]
  · have hx : x ≠ 0 := fun h => h0 (by simp [h])
    simp [h0, h1, h2, hx]
  · have hx : x ≠ 0 := fun h => h0 (by simp [h])
    simp [h0, h1, h2, hx]

-- Define S_R and prove pair sum = S_R indicator sum
private noncomputable def dirSet (p : ℕ) [Fact p.Prime] (R : Finset (ZMod p)) :
    Finset (Fin 3 → ZMod p) :=
  R.biUnion (fun i => ((Finset.univ : Finset (ZMod p)).erase 0).image (fun t => t • vec3 p i))

private lemma dirSet_inj {i₁ i₂ t₁ t₂ : ZMod p} (ht1 : t₁ ≠ 0) (ht2 : t₂ ≠ 0)
    (h : t₁ • vec3 p i₁ = t₂ • vec3 p i₂) : i₁ = i₂ ∧ t₁ = t₂ := by
  have h0 : t₁ = t₂ := by
    have := congr_fun h 0
    simpa [vec3] using this
  subst h0
  have h1 : t₁ * i₁ = t₁ * i₂ := by
    have := congr_fun h 1
    simpa [vec3] using this
  exact ⟨mul_left_cancel₀ ht1 h1, rfl⟩

private lemma pair_sum_eq_fib_sum (i : ZMod p) (S : Finset (Fin 3 → ZMod p)) :
    ∑ y : ZMod p × ZMod p, (fib p i S y).card * ((fib p i S y).card - 1) =
      ∑ a₁ ∈ S, ∑ a₂ ∈ S, if (∃ t : ZMod p, t ≠ 0 ∧ a₁ - a₂ = t • vec3 p i) then (1 : ℕ) else 0 := by
  -- On each fiber y, n*(n-1) = card of off-diagonal pairs in fib ×ˢ fib
  have hfib : ∀ y : ZMod p × ZMod p,
      (fib p i S y).card * ((fib p i S y).card - 1) =
        ((fib p i S y ×ˢ fib p i S y).filter (fun tt => tt.1 ≠ tt.2)).card := by
    intro y
    have hdiag : (fib p i S y ×ˢ fib p i S y).card =
        ((fib p i S y ×ˢ fib p i S y).filter (fun tt => tt.1 ≠ tt.2)).card +
        ((fib p i S y ×ˢ fib p i S y).filter (fun tt => tt.1 = tt.2)).card := by
      simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun tt _ => by by_cases h : tt.1 = tt.2 <;> simp [h]
    have heqdiag : ((fib p i S y ×ˢ fib p i S y).filter (fun tt => tt.1 = tt.2)).card =
        (fib p i S y).card := by
      refine Finset.card_bij (fun tt _ => tt.1) ?_ ?_ ?_
      · intro tt htt; simp only [mem_filter, mem_product] at htt; exact htt.1.1
      · intro a ha b hb hab
        simp only [mem_filter, mem_product] at ha hb
        exact Prod.ext hab (ha.2.symm.trans (hab.trans hb.2))
      · intro t ht; exact ⟨(t, t), by simp [ht], rfl⟩
    rw [Finset.card_product, heqdiag] at hdiag
    have hle : (fib p i S y).card ≤ (fib p i S y).card * (fib p i S y).card :=
      Nat.le_mul_self _
    rw [Nat.mul_sub_left_distrib, mul_one]
    omega
  simp_rw [hfib]
  -- Bijection from Sigma y (off-diag in fib y) to off-diag pairs in S ×ˢ S with proj i a1 = proj i a2
  have hrhs : ∑ a₁ ∈ S, ∑ a₂ ∈ S, (if ∃ t : ZMod p, t ≠ 0 ∧ a₁ - a₂ = t • vec3 p i then (1 : ℕ) else 0) =
      ((S ×ˢ S).filter (fun aa => proj p i aa.1 = proj p i aa.2 ∧ aa.1 0 ≠ aa.2 0)).card := by
    simp_rw [sub_eq_smul_iff, Finset.card_filter, Finset.sum_product]
  rw [hrhs]
  rw [← Finset.card_sigma]
  refine Finset.card_bij (fun x _ => (lift p i x.2.1 x.1, lift p i x.2.2 x.1)) ?_ ?_ ?_
  · rintro ⟨y, t₁, t₂⟩ hx
    simp only [mem_sigma, mem_univ, true_and, mem_filter, mem_product, fib] at hx
    simp only [mem_filter, mem_product]
    refine ⟨⟨hx.1.1, hx.1.2⟩, by simp [proj_lift], ?_⟩
    simpa [lift] using hx.2
  · rintro ⟨y₁, s₁, s₂⟩ _ ⟨y₂, t₁, t₂⟩ _ h
    have h1 := congr_arg Prod.fst h
    have h2 := congr_arg Prod.snd h
    have hy : y₁ = y₂ := by
      have := congr_arg (proj p i) h1
      simpa [proj_lift] using this
    have hs1 : s₁ = t₁ := by
      have := congr_fun h1 0
      simpa [lift] using this
    have hs2 : s₂ = t₂ := by
      have := congr_fun h2 0
      simpa [lift] using this
    subst hy; subst hs1; subst hs2; rfl
  · rintro ⟨a₁, a₂⟩ ha
    simp only [mem_filter, mem_product] at ha
    refine ⟨⟨proj p i a₁, a₁ 0, a₂ 0⟩, ?_, ?_⟩
    · simp only [mem_sigma, mem_univ, true_and, mem_filter, mem_product, fib, mem_univ, true_and]
      refine ⟨⟨?_, ?_⟩, ha.2.2⟩
      · rw [lift_proj]; exact ha.1.1
      · rw [ha.2.1, lift_proj]; exact ha.1.2
    · ext1 <;> [exact lift_proj i a₁; exact (by rw [ha.2.1, lift_proj])]

private lemma sum_pair_eq_dirSet (R : Finset (ZMod p)) (S : Finset (Fin 3 → ZMod p)) :
    ∑ i ∈ R, ∑ y : ZMod p × ZMod p, (fib p i S y).card * ((fib p i S y).card - 1) =
      ∑ a₁ ∈ S, ∑ a₂ ∈ S, if a₁ - a₂ ∈ dirSet p R then (1 : ℕ) else 0 := by
  simp_rw [pair_sum_eq_fib_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a₁ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a₂ _ => ?_
  have hmem_dir : a₁ - a₂ ∈ dirSet p R ↔ ∃ i ∈ R, ∃ t : ZMod p, t ≠ 0 ∧ a₁ - a₂ = t • vec3 p i := by
    simp only [dirSet, Finset.mem_biUnion, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro ⟨i, hi, t, ht, h⟩; exact ⟨i, hi, t, ht, h.symm⟩
    · rintro ⟨i, hi, t, ht, h⟩; exact ⟨i, hi, t, ht, h.symm⟩
  by_cases hmem : ∃ i ∈ R, ∃ t : ZMod p, t ≠ 0 ∧ a₁ - a₂ = t • vec3 p i
  · have hmem' : a₁ - a₂ ∈ dirSet p R := hmem_dir.mpr hmem
    simp only [hmem', ↓reduceIte]
    rcases hmem with ⟨i₀, hi₀, t₀, ht₀, h₀⟩
    rw [Finset.sum_eq_single i₀]
    · have hex : ∃ t : ZMod p, t ≠ 0 ∧ a₁ - a₂ = t • vec3 p i₀ := ⟨t₀, ht₀, h₀⟩
      simp [hex]
    · intro i hi hii
      have hnot : ¬ ∃ t : ZMod p, t ≠ 0 ∧ a₁ - a₂ = t • vec3 p i := by
        rintro ⟨t, ht, h⟩
        rw [h₀] at h
        exact hii (dirSet_inj ht₀ ht h).1.symm
      simp [hnot]
    · intro habs; exact absurd hi₀ habs
  · have hmem' : a₁ - a₂ ∉ dirSet p R := fun h => hmem (hmem_dir.mp h)
    simp only [hmem', ↓reduceIte]
    rw [Finset.sum_eq_zero]
    intro i hi
    have hnot : ¬ ∃ t : ZMod p, t ≠ 0 ∧ a₁ - a₂ = t • vec3 p i := fun ⟨t, ht, h⟩ =>
      hmem ⟨i, hi, t, ht, h⟩
    simp [hnot]

private lemma card_roots_le_two (ξ : Fin 3 → ZMod p) (hξ : ξ ≠ 0) (R : Finset (ZMod p)) :
    (R.filter (fun i => ∑ j : Fin 3, ξ j * vec3 p i j = 0)).card ≤ 2 := by
  let Q : Polynomial (ZMod p) :=
    Polynomial.C (ξ 0) + Polynomial.C (ξ 1) * Polynomial.X + Polynomial.C (ξ 2) * Polynomial.X ^ 2
  have hQ_ne : Q ≠ 0 := by
    intro hQ
    apply hξ
    ext j
    fin_cases j
    · have := congr_arg (fun f : Polynomial (ZMod p) => f.coeff 0) hQ
      simpa [Q] using this
    · have := congr_arg (fun f : Polynomial (ZMod p) => f.coeff 1) hQ
      simpa [Q] using this
    · have := congr_arg (fun f : Polynomial (ZMod p) => f.coeff 2) hQ
      simpa [Q] using this
  have hdeg : Q.natDegree ≤ 2 := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm => ?_
    have h0 : m ≠ 0 := by omega
    have h1 : 1 ≠ m := by omega
    have h2 : m ≠ 2 := by omega
    simp [Q, Polynomial.coeff_C, Polynomial.coeff_X, Polynomial.coeff_X_pow, h0, h1, h2]
  have heval : ∀ i : ZMod p, Q.eval i = ∑ j : Fin 3, ξ j * vec3 p i j := by
    intro i
    simp [Q, vec3, Fin.sum_univ_three]
  have hsub : R.filter (fun i => ∑ j : Fin 3, ξ j * vec3 p i j = 0) ⊆ Q.roots.toFinset := by
    intro i hi
    simp only [Finset.mem_filter, Multiset.mem_toFinset, Polynomial.mem_roots hQ_ne, Polynomial.IsRoot] at hi ⊢
    rw [heval i]
    exact hi.2
  calc (R.filter (fun i => ∑ j : Fin 3, ξ j * vec3 p i j = 0)).card
      ≤ Q.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ Multiset.card Q.roots := Multiset.toFinset_card_le _
    _ ≤ Q.natDegree := Polynomial.card_roots' Q
    _ ≤ 2 := hdeg

private lemma fourier_bound (R : Finset (ZMod p)) (S : Finset (Fin 3 → ZMod p)) :
    p ^ 3 * ∑ i ∈ R, ∑ y : ZMod p × ZMod p, (fib p i S y).card * ((fib p i S y).card - 1) ≤
      R.card * (p - 1) * S.card ^ 2 +
        (if 2 * p > R.card then (2 * p - R.card) * S.card * (p ^ 3 - S.card) else 0) := by
  rw [sum_pair_eq_dirSet]
  let E : ℕ := ∑ a₁ ∈ S, ∑ a₂ ∈ S, if a₁ - a₂ ∈ dirSet p R then 1 else 0
  let Fhat (ξ : Fin 3 → ZMod p) : ℂ := ∑ a ∈ S, psi p ξ a
  let lam (ξ : Fin 3 → ZMod p) : ℂ := ∑ s ∈ dirSet p R, starRingEnd ℂ (psi p ξ s)
  -- Express p^3 * E in terms of Fhat and lam
  have hE_complex : ((p ^ 3 * E : ℕ) : ℂ) = ∑ ξ : Fin 3 → ZMod p, ((‖Fhat ξ‖ ^ 2 : ℝ) : ℂ) * lam ξ := by
    have h1 : ((p ^ 3 * E : ℕ) : ℂ) =
        ∑ a₁ ∈ S, ∑ a₂ ∈ S, ∑ s ∈ dirSet p R, ∑ ξ : Fin 3 → ZMod p, psi p ξ (a₁ - a₂ - s) := by
      push_cast [E]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a₂ _ => ?_
      have hinner : ∑ s ∈ dirSet p R, ∑ ξ : Fin 3 → ZMod p, psi p ξ (a₁ - a₂ - s) =
          ∑ s ∈ dirSet p R, if a₁ - a₂ = s then (p ^ 3 : ℂ) else 0 := by
        refine Finset.sum_congr rfl fun s _ => ?_
        simp_rw [sum_psi, sub_eq_zero]
      rw [hinner]
      split_ifs with hmem
      · rw [Finset.sum_eq_single (a₁ - a₂)]
        · simp
        · intro s _ hs; simp [hs.symm]
        · intro h; exact absurd hmem h
      · rw [Finset.sum_eq_zero]
        · simp
        · intro s hs; have hne : a₁ - a₂ ≠ s := fun heq => hmem (heq ▸ hs); simp [hne]
    rw [h1]
    simp_rw [psi_sub, mul_assoc]
    -- swap sums to put ξ on outside
    have hswap1 : ∀ a₁ a₂ : Fin 3 → ZMod p,
        (∑ s ∈ dirSet p R, ∑ ξ : Fin 3 → ZMod p,
          psi p ξ a₁ * (starRingEnd ℂ (psi p ξ a₂) * starRingEnd ℂ (psi p ξ s))) =
        ∑ ξ : Fin 3 → ZMod p, ∑ s ∈ dirSet p R,
          psi p ξ a₁ * (starRingEnd ℂ (psi p ξ a₂) * starRingEnd ℂ (psi p ξ s)) := fun _ _ => Finset.sum_comm
    simp_rw [hswap1]
    have hswap2 : ∀ a₁ : Fin 3 → ZMod p,
        (∑ a₂ ∈ S, ∑ ξ : Fin 3 → ZMod p, ∑ s ∈ dirSet p R,
          psi p ξ a₁ * (starRingEnd ℂ (psi p ξ a₂) * starRingEnd ℂ (psi p ξ s))) =
        ∑ ξ : Fin 3 → ZMod p, ∑ a₂ ∈ S, ∑ s ∈ dirSet p R,
          psi p ξ a₁ * (starRingEnd ℂ (psi p ξ a₂) * starRingEnd ℂ (psi p ξ s)) := fun _ => Finset.sum_comm
    simp_rw [hswap2]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    have hnorm : ((‖Fhat ξ‖ ^ 2 : ℝ) : ℂ) = Fhat ξ * starRingEnd ℂ (Fhat ξ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hnorm]
    simp only [Fhat, lam, map_sum]
    symm
    calc ((∑ a₁ ∈ S, psi p ξ a₁) * ∑ a₂ ∈ S, (starRingEnd ℂ) (psi p ξ a₂)) *
          ∑ s ∈ dirSet p R, (starRingEnd ℂ) (psi p ξ s)
        = (∑ a₁ ∈ S, ∑ a₂ ∈ S, psi p ξ a₁ * (starRingEnd ℂ) (psi p ξ a₂)) *
            ∑ s ∈ dirSet p R, (starRingEnd ℂ) (psi p ξ s) := by
          congr 1
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a₁ _ => ?_
          rw [Finset.mul_sum]
      _ = ∑ a₁ ∈ S, ∑ a₂ ∈ S, ∑ s ∈ dirSet p R,
            psi p ξ a₁ * ((starRingEnd ℂ) (psi p ξ a₂) * (starRingEnd ℂ) (psi p ξ s)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a₁ _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a₂ _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun s _ => mul_assoc _ _ _
  -- Evaluate lam ξ
  have hlam : ∀ ξ : Fin 3 → ZMod p,
      lam ξ = (p : ℂ) * ((R.filter (fun i => ∑ j : Fin 3, ξ j * vec3 p i j = 0)).card : ℂ) - (R.card : ℂ) := by
    intro ξ
    simp only [lam, dirSet]
    rw [Finset.sum_biUnion]
    · have hinner : ∀ i ∈ R, ∑ s ∈ ((Finset.univ : Finset (ZMod p)).erase 0).image (fun t => t • vec3 p i),
          starRingEnd ℂ (psi p ξ s) =
          (if ∑ j : Fin 3, ξ j * vec3 p i j = 0 then (p : ℂ) else 0) - 1 := by
        intro i _
        rw [Finset.sum_image]
        · have hterm : ∀ t : ZMod p, starRingEnd ℂ (psi p ξ (t • vec3 p i)) =
              ZMod.stdAddChar (t * -(∑ j : Fin 3, ξ j * vec3 p i j)) := by
            intro t
            rw [← psi_neg]
            simp only [psi, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
            congr 1
            simp only [Finset.mul_sum, mul_neg, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun j _ => by ring
          simp_rw [hterm]
          rw [Finset.sum_erase_eq_sub (Finset.mem_univ (0 : ZMod p))]
          simp only [zero_mul, AddChar.map_zero_eq_one]
          simp_rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p), ZMod.card, neg_eq_zero,
            Nat.cast_ite, Nat.cast_zero]
        · intro t₁ _ t₂ _ ht
          exact vec3_smul_inj i ht
      rw [Finset.sum_congr rfl hinner, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 1
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    · intro i₁ _ i₂ _ hii
      change Disjoint _ _
      rw [Finset.disjoint_left]
      rintro x hx₁ hx₂
      simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true] at hx₁ hx₂
      rcases hx₁ with ⟨t₁, ht1, rfl⟩
      rcases hx₂ with ⟨t₂, ht2, h⟩
      exact hii (dirSet_inj ht1 ht2 h.symm).1
  -- Evaluate Fhat 0 and sum of ||Fhat||^2
  have hF0 : ‖Fhat 0‖ ^ 2 = (S.card : ℝ) ^ 2 := by
    have : Fhat 0 = (S.card : ℂ) := by
      simp [Fhat, psi]
    rw [this, Complex.norm_natCast, sq]
  have hsum_Fhat : ∑ ξ : Fin 3 → ZMod p, ‖Fhat ξ‖ ^ 2 = (p ^ 3 : ℝ) * (S.card : ℝ) := by
    have hc : (∑ ξ : Fin 3 → ZMod p, ((‖Fhat ξ‖ ^ 2 : ℝ) : ℂ)) = ((p ^ 3 * S.card : ℕ) : ℂ) := by
      have hnorm : ∀ ξ, ((‖Fhat ξ‖ ^ 2 : ℝ) : ℂ) = ∑ a₁ ∈ S, ∑ a₂ ∈ S, psi p ξ (a₁ - a₂) := by
        intro ξ
        symm
        calc ∑ a₁ ∈ S, ∑ a₂ ∈ S, psi p ξ (a₁ - a₂)
            = (∑ a₁ ∈ S, psi p ξ a₁) * ∑ a₂ ∈ S, (starRingEnd ℂ) (psi p ξ a₂) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun a₁ _ => ?_
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun a₂ _ => psi_sub ξ a₁ a₂
          _ = Fhat ξ * starRingEnd ℂ (Fhat ξ) := by simp [Fhat, map_sum]
          _ = ((‖Fhat ξ‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      simp_rw [hnorm]
      rw [Finset.sum_comm]
      have hswap2 : (∑ a₁ ∈ S, ∑ ξ : Fin 3 → ZMod p, ∑ a₂ ∈ S, psi p ξ (a₁ - a₂)) =
          ∑ a₁ ∈ S, ∑ a₂ ∈ S, ∑ ξ : Fin 3 → ZMod p, psi p ξ (a₁ - a₂) := by
        refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_comm
      rw [hswap2]
      simp_rw [sum_psi, sub_eq_zero]
      have hdiag : ∀ a₁ ∈ S, (∑ a₂ ∈ S, if a₁ = a₂ then (p ^ 3 : ℂ) else 0) = (p ^ 3 : ℂ) := by
        intro a₁ ha₁
        rw [Finset.sum_eq_single a₁]
        · simp
        · intro b _ hb; simp [hb.symm]
        · intro h; exact absurd ha₁ h
      rw [Finset.sum_congr rfl hdiag, Finset.sum_const, nsmul_eq_mul]
      push_cast; ring
    have := congr_arg Complex.re hc
    simp only [Complex.re_sum, Complex.ofReal_re, Complex.natCast_re] at this
    simpa using this
  -- Take real part of hE_complex and bound!
  have hre : ((p ^ 3 * E : ℕ) : ℝ) =
      ∑ ξ : Fin 3 → ZMod p, ‖Fhat ξ‖ ^ 2 *
        ((p : ℝ) * ((R.filter (fun i => ∑ j : Fin 3, ξ j * vec3 p i j = 0)).card : ℝ) - (R.card : ℝ)) := by
    have := congr_arg Complex.re hE_complex
    simp only [Complex.natCast_re, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero] at this
    rw [this]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    congr 1
    rw [hlam ξ]
    simp
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 3 → ZMod p))] at hre
  have h0_term : ‖Fhat 0‖ ^ 2 * ((p : ℝ) * ((R.filter (fun i => ∑ j : Fin 3, (0 : Fin 3 → ZMod p) j * vec3 p i j = 0)).card : ℝ) - (R.card : ℝ)) =
      (R.card : ℝ) * ((p : ℝ) - 1) * (S.card : ℝ) ^ 2 := by
    rw [hF0]
    have hfilt : R.filter (fun i => ∑ j : Fin 3, (0 : Fin 3 → ZMod p) j * vec3 p i j = 0) = R := by
      ext i; simp
    rw [hfilt]
    ring
  have hrest_le : ∑ ξ ∈ Finset.univ.erase (0 : Fin 3 → ZMod p), ‖Fhat ξ‖ ^ 2 *
        ((p : ℝ) * ((R.filter (fun i => ∑ j : Fin 3, ξ j * vec3 p i j = 0)).card : ℝ) - (R.card : ℝ)) ≤
      (if 2 * p > R.card then ((2 * p - R.card : ℕ) : ℝ) else 0) * ((p ^ 3 : ℝ) * (S.card : ℝ) - (S.card : ℝ) ^ 2) := by
    have hle_each : ∀ ξ ∈ Finset.univ.erase (0 : Fin 3 → ZMod p),
        ‖Fhat ξ‖ ^ 2 * ((p : ℝ) * ((R.filter (fun i => ∑ j : Fin 3, ξ j * vec3 p i j = 0)).card : ℝ) - (R.card : ℝ)) ≤
        ‖Fhat ξ‖ ^ 2 * (if 2 * p > R.card then ((2 * p - R.card : ℕ) : ℝ) else 0) := by
      intro ξ hξ
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      have h2 := card_roots_le_two ξ (Finset.ne_of_mem_erase hξ) R
      have h2r : ((R.filter (fun i => ∑ j : Fin 3, ξ j * vec3 p i j = 0)).card : ℝ) ≤ 2 := by exact_mod_cast h2
      have hp_mul : (p : ℝ) * ((R.filter (fun i => ∑ j : Fin 3, ξ j * vec3 p i j = 0)).card : ℝ) ≤ (p : ℝ) * 2 :=
        mul_le_mul_of_nonneg_left h2r (Nat.cast_nonneg p)
      split_ifs with hgt
      · rw [Nat.cast_sub hgt.le]
        push_cast
        linarith
      · have hleR : 2 * p ≤ R.card := by omega
        have hleR' : (2 : ℝ) * p ≤ R.card := by exact_mod_cast hleR
        linarith
    calc ∑ ξ ∈ Finset.univ.erase 0, _
        ≤ ∑ ξ ∈ Finset.univ.erase 0, ‖Fhat ξ‖ ^ 2 * (if 2 * p > R.card then ((2 * p - R.card : ℕ) : ℝ) else 0) :=
          Finset.sum_le_sum hle_each
      _ = (if 2 * p > R.card then ((2 * p - R.card : ℕ) : ℝ) else 0) * ∑ ξ ∈ Finset.univ.erase 0, ‖Fhat ξ‖ ^ 2 := by
          rw [← Finset.sum_mul, mul_comm]
      _ = _ := by
          congr 1
          have := Finset.add_sum_erase (Finset.univ : Finset (Fin 3 → ZMod p)) (fun ξ => ‖Fhat ξ‖ ^ 2) (Finset.mem_univ 0)
          rw [hsum_Fhat, hF0] at this
          linarith
  have hS_le : S.card ≤ p ^ 3 := by
    simpa [ZMod.card] using (Finset.card_le_univ S)
  have hboundR : ((p ^ 3 * E : ℕ) : ℝ) ≤
      ((R.card * (p - 1) * S.card ^ 2 + (if 2 * p > R.card then (2 * p - R.card) * S.card * (p ^ 3 - S.card) else 0) : ℕ) : ℝ) := by
    rw [hre, h0_term]
    have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_le
    push_cast [Nat.cast_sub hp1, Nat.cast_sub hS_le]
    split_ifs with hgt
    · calc (R.card : ℝ) * ((p : ℝ) - 1) * (S.card : ℝ) ^ 2 +
            ∑ ξ ∈ Finset.univ.erase (0 : Fin 3 → ZMod p), ‖Fhat ξ‖ ^ 2 *
              ((p : ℝ) * ((R.filter (fun i => ∑ j : Fin 3, ξ j * vec3 p i j = 0)).card : ℝ) - (R.card : ℝ))
          ≤ (R.card : ℝ) * ((p : ℝ) - 1) * (S.card : ℝ) ^ 2 +
              ((2 * p - R.card : ℕ) : ℝ) * ((p ^ 3 : ℝ) * (S.card : ℝ) - (S.card : ℝ) ^ 2) :=
            add_le_add le_rfl (by simp only [hgt, ↓reduceIte] at hrest_le; exact hrest_le)
        _ = (R.card : ℝ) * ((p : ℝ) - 1) * (S.card : ℝ) ^ 2 +
              ((2 * p - R.card : ℕ) : ℝ) * (S.card : ℝ) * ((p ^ 3 : ℝ) - (S.card : ℝ)) := by ring
    · calc (R.card : ℝ) * ((p : ℝ) - 1) * (S.card : ℝ) ^ 2 +
            ∑ ξ ∈ Finset.univ.erase (0 : Fin 3 → ZMod p), ‖Fhat ξ‖ ^ 2 *
              ((p : ℝ) * ((R.filter (fun i => ∑ j : Fin 3, ξ j * vec3 p i j = 0)).card : ℝ) - (R.card : ℝ))
          ≤ (R.card : ℝ) * ((p : ℝ) - 1) * (S.card : ℝ) ^ 2 +
              0 * ((p ^ 3 : ℝ) * (S.card : ℝ) - (S.card : ℝ) ^ 2) :=
            add_le_add le_rfl (by simp only [hgt, ↓reduceIte] at hrest_le; exact hrest_le)
        _ = (R.card : ℝ) * ((p : ℝ) - 1) * (S.card : ℝ) ^ 2 + 0 := by ring
  exact_mod_cast hboundR

end

-- Section 4: Recurrence, 1-step growth, induction, and p = 251 counterexample

private def recStepFast (p N r a : ℕ) : ℕ :=
  if a > N / 2 then a else
  let D := r * N
  let M_num := r * N + r * (p - 1) * a + (if 2 * p > r then (2 * p - r) * (N - a) else 0)
  let g1 := if M_num < (p - 1) * D then
      (2 * (D * (p - 1) - M_num) ^ 2 * a) / ((p - 1) ^ 2 * M_num * D)
    else 0
  let g2 := (8 * (r - 2) * a * (N - a)) / (r * N * p)
  a + max g1 g2

private def recRun (p N half s : ℕ) : ℕ → ℕ → ℕ
  | 0, a => a
  | n + 1, a => recRun p N half (s + 1) n (recStepFast p N (half - s) a)

set_option maxRecDepth 2000 in
private theorem recRun_251 : recRun 251 (251 ^ 3) 125 3 117 27 > 251 ^ 3 / 2 := by decide

private lemma recStepFast_ge_self (p N r a : ℕ) : a ≤ recStepFast p N r a := by
  unfold recStepFast
  by_cases h : a > N / 2
  · simp [h]
  · simp only [h, ↓reduceIte]
    exact Nat.le_add_right _ _

private lemma light_card_le_fib_gain {p n : ℕ} (hn : n ≤ p) :
    2 * (if 1 ≤ n ∧ n ≤ p - 2 then 1 else 0) ≤ (if n = 0 then 0 else min 2 (p - n)) := by
  split_ifs <;> omega

private lemma light_sum_bound {p n : ℕ} (hp1 : 1 ≤ p) (hn : n ≤ p) :
    (n : ℝ) * ((p : ℝ) - 1 - (n : ℝ)) ≤
      ((p : ℝ) - 1) * (if 1 ≤ n ∧ n ≤ p - 2 then (n : ℝ) else 0) := by
  have hnp : (n : ℝ) ≤ p := by exact_mod_cast hn
  have hp1r : (1 : ℝ) ≤ p := by exact_mod_cast hp1
  split_ifs with h
  · nlinarith
  · have hcases : n = 0 ∨ n = p - 1 ∨ n = p := by omega
    rcases hcases with rfl | rfl | rfl
    · simp
    · simp [Nat.cast_sub hp1]
    · nlinarith

private lemma method2_pointwise {p n : ℕ} (hp8 : 8 ≤ p) (hn : n ≤ p) :
    8 * n * (p - n) ≤ p ^ 2 * (if n = 0 then 0 else min 2 (p - n)) := by
  by_cases hn0 : n = 0
  · simp [hn0]
  · rw [if_neg hn0]
    by_cases hnp : n = p
    · simp [hnp]
    · by_cases hnp1 : n = p - 1
      · have hmin : min 2 (p - n) = 1 := by omega
        have hsub : p - n = 1 := by omega
        rw [hmin, hsub, hnp1]
        zify [show 1 ≤ p by omega]
        nlinarith
      · have hmin : min 2 (p - n) = 2 := by omega
        rw [hmin]
        zify [hn]
        nlinarith [sq_nonneg ((p : ℤ) - 2 * n)]

private lemma card_le_card_add_of_nonempty {α : Type*} [AddCommGroup α] [DecidableEq α]
    (S T : Finset α) (hT : T.Nonempty) : S.card ≤ (S + T).card := by
  rcases hT with ⟨t, ht⟩
  refine Finset.card_le_card_of_injOn (fun x => x + t) (fun x hx => ?_) (fun x₁ _ x₂ _ h => ?_)
  · exact Finset.add_mem_add hx ht
  · exact add_right_cancel h

private lemma cauchy_schwarz_real_aux {p r a D M_num S1 S2 Lsum Csum Gsum : ℝ}
    (hr0 : 0 < r) (ha0 : 0 < a) (hD0 : 0 ≤ D) (hM0 : 0 ≤ M_num)
    (hM : M_num ≤ D * (p - 1))
    (hS1 : S1 = r * a)
    (hDS2 : D * S2 ≤ r * a * M_num)
    (hL_diff : (p - 1) * S1 - S2 ≤ (p - 1) * Lsum)
    (hCS : Lsum ^ 2 ≤ Csum * S2)
    (hC0 : 0 ≤ Csum)
    (h2C : 2 * Csum ≤ Gsum) :
    r * (2 * (D * (p - 1) - M_num) ^ 2 * a) ≤ (p - 1) ^ 2 * M_num * D * Gsum := by
  have hL_low : (D * (p - 1) - M_num) * r * a ≤ D * (p - 1) * Lsum := by
    have hD_diff := mul_le_mul_of_nonneg_left hL_diff hD0
    rw [hS1] at hD_diff
    linarith
  have hnonneg_L : 0 ≤ (D * (p - 1) - M_num) * r * a := by
    have h1 : 0 ≤ D * (p - 1) - M_num := sub_nonneg.mpr hM
    positivity
  have hsq_L := pow_le_pow_left₀ hnonneg_L hL_low 2
  have hstep1 : D ^ 2 * Lsum ^ 2 ≤ D * Csum * (r * a * M_num) := by
    calc D ^ 2 * Lsum ^ 2
        ≤ D ^ 2 * (Csum * S2) := mul_le_mul_of_nonneg_left hCS (sq_nonneg _)
      _ = D * Csum * (D * S2) := by ring
      _ ≤ D * Csum * (r * a * M_num) := mul_le_mul_of_nonneg_left hDS2 (mul_nonneg hD0 hC0)
  have hstep2 := mul_le_mul_of_nonneg_left hstep1 (sq_nonneg (p - 1))
  have hcombined : (D * (p - 1) - M_num) ^ 2 * r ^ 2 * a ^ 2 ≤
      (p - 1) ^ 2 * M_num * D * r * a * Csum := by
    calc (D * (p - 1) - M_num) ^ 2 * r ^ 2 * a ^ 2
        = ((D * (p - 1) - M_num) * r * a) ^ 2 := by ring
      _ ≤ (D * (p - 1) * Lsum) ^ 2 := hsq_L
      _ = (p - 1) ^ 2 * (D ^ 2 * Lsum ^ 2) := by ring
      _ ≤ (p - 1) ^ 2 * (D * Csum * (r * a * M_num)) := hstep2
      _ = (p - 1) ^ 2 * M_num * D * r * a * Csum := by ring
  have hcancel : r * ((D * (p - 1) - M_num) ^ 2 * a) ≤ (p - 1) ^ 2 * M_num * D * Csum := by
    apply le_of_mul_le_mul_left _ (mul_pos hr0 ha0)
    calc r * a * (r * ((D * (p - 1) - M_num) ^ 2 * a))
        = (D * (p - 1) - M_num) ^ 2 * r ^ 2 * a ^ 2 := by ring
      _ ≤ (p - 1) ^ 2 * M_num * D * r * a * Csum := hcombined
      _ = r * a * ((p - 1) ^ 2 * M_num * D * Csum) := by ring
  calc r * (2 * (D * (p - 1) - M_num) ^ 2 * a)
      = 2 * (r * ((D * (p - 1) - M_num) ^ 2 * a)) := by ring
    _ ≤ 2 * ((p - 1) ^ 2 * M_num * D * Csum) := by linarith
    _ = (p - 1) ^ 2 * M_num * D * (2 * Csum) := by ring
    _ ≤ (p - 1) ^ 2 * M_num * D * Gsum :=
        mul_le_mul_of_nonneg_left h2C (by positivity)

private lemma method2_alg_aux {p r a N SumNpn SumNN1 : ℕ}
    (hp1 : 1 ≤ p) (hr2 : 2 ≤ r) (ha_le : a ≤ N) (hr2p : r ≤ 2 * p)
    (hid : SumNpn + SumNN1 = r * (p - 1) * a)
    (hfb : N * SumNN1 ≤ r * (p - 1) * a ^ 2 + (2 * p - r) * a * (N - a)) :
    (r - 2) * p * a * (N - a) ≤ N * SumNpn := by
  zify [hp1, hr2, ha_le, hr2p] at hid hfb ⊢
  have hidN : (N : ℤ) * SumNpn + (N : ℤ) * SumNN1 = (N : ℤ) * r * (p - 1) * a := by
    linear_combination (N : ℤ) * hid
  have halg : ((r : ℤ) - 2) * p * a * (N - a) =
      (N : ℤ) * r * (p - 1) * a - (r * (p - 1) * a ^ 2 + (2 * p - r) * a * (N - a)) := by
    ring
  linarith

private lemma step_growth_g1 (p : ℕ) [Fact p.Prime] (hp8 : 8 ≤ p)
    (R : Finset (ZMod p)) (hR : 1 ≤ R.card)
    (S : Finset (Fin 3 → ZMod p)) (hS_pos : 0 < S.card) :
    let N := p ^ 3
    let r := R.card
    let a := S.card
    let D := r * N
    let M_num := r * N + r * (p - 1) * a + (if 2 * p > r then (2 * p - r) * (N - a) else 0)
    r * (if M_num < (p - 1) * D then
        (2 * (D * (p - 1) - M_num) ^ 2 * a) / ((p - 1) ^ 2 * M_num * D) else 0) ≤
      ∑ i ∈ R, ∑ y : ZMod p × ZMod p,
        if (fib p i S y).card = 0 then 0 else min 2 (p - (fib p i S y).card) := by
  intro N r a D M_num
  split_ifs with hM
  · have hp1 : 1 ≤ p := by omega
    have hr_le : r ≤ p := by simpa [r, ZMod.card] using (Finset.card_le_univ R)
    have hr2p : 2 * p > r := by omega
    have ha_le : a ≤ N := by simpa [a, N, ZMod.card] using (Finset.card_le_univ S)
    have hDpos : 0 < D := by dsimp [D, N]; positivity
    have hMpos : 0 < M_num := by
      have : D ≤ M_num := by dsimp [M_num, D]; omega
      omega
    have hpos_den : 0 < (p - 1) ^ 2 * M_num * D := by
      have hp1pos : 0 < p - 1 := by omega
      positivity
    let P := R ×ˢ (Finset.univ : Finset (ZMod p × ZMod p))
    let Gsum_nat : ℕ := ∑ i ∈ R, ∑ y : ZMod p × ZMod p,
      if (fib p i S y).card = 0 then 0 else min 2 (p - (fib p i S y).card)
    have hn_le : ∀ i (y : ZMod p × ZMod p), (fib p i S y).card ≤ p := fun i y => by
      simpa [ZMod.card] using (Finset.card_le_univ (fib p i S y))
    have hS1_nat : ∑ x ∈ P, (fib p x.1 S x.2).card = r * a := by
      dsimp only [P]
      rw [Finset.sum_product]
      have hconst : ∀ i ∈ R, ∑ y : ZMod p × ZMod p, (fib p i S y).card = a := fun i _ =>
        (card_eq_sum_fib i S).symm
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
      rfl
    have hS2_nat : N * ∑ x ∈ P, (fib p x.1 S x.2).card ^ 2 ≤ a * M_num := by
      have hsq : ∀ x ∈ P, (fib p x.1 S x.2).card ^ 2 =
          (fib p x.1 S x.2).card + (fib p x.1 S x.2).card * ((fib p x.1 S x.2).card - 1) := by
        intro x _
        rcases Nat.eq_zero_or_pos (fib p x.1 S x.2).card with h0 | hpos
        · simp [h0]
        · zify [hpos]; ring
      rw [Finset.sum_congr rfl hsq, Finset.sum_add_distrib, Nat.mul_add, hS1_nat]
      have hsum2 : ∑ x ∈ P, (fib p x.1 S x.2).card * ((fib p x.1 S x.2).card - 1) =
          ∑ i ∈ R, ∑ y : ZMod p × ZMod p, (fib p i S y).card * ((fib p i S y).card - 1) := by
        dsimp only [P]; rw [Finset.sum_product]
      rw [hsum2]
      have hfb := fourier_bound R S
      calc N * (r * a) + N * ∑ i ∈ R, ∑ y : ZMod p × ZMod p,
            (fib p i S y).card * ((fib p i S y).card - 1)
          ≤ N * (r * a) + (r * (p - 1) * a ^ 2 +
              (if 2 * p > r then (2 * p - r) * a * (N - a) else 0)) :=
            Nat.add_le_add_left hfb _
        _ = a * M_num := by
            dsimp only [M_num]
            simp only [hr2p, ↓reduceIte]
            ring
    let l : ZMod p × (ZMod p × ZMod p) → ℝ := fun x =>
      if 1 ≤ (fib p x.1 S x.2).card ∧ (fib p x.1 S x.2).card ≤ p - 2
      then ((fib p x.1 S x.2).card : ℝ) else 0
    let c : ZMod p × (ZMod p × ZMod p) → ℝ := fun x =>
      if 1 ≤ (fib p x.1 S x.2).card ∧ (fib p x.1 S x.2).card ≤ p - 2 then (1 : ℝ) else 0
    have hS1r : ∑ x ∈ P, ((fib p x.1 S x.2).card : ℝ) = (r : ℝ) * (a : ℝ) := by
      exact_mod_cast hS1_nat
    have hDS2r : (D : ℝ) * ∑ x ∈ P, ((fib p x.1 S x.2).card : ℝ) ^ 2 ≤ (r : ℝ) * (a : ℝ) * (M_num : ℝ) := by
      have h1 : ((N * ∑ x ∈ P, (fib p x.1 S x.2).card ^ 2 : ℕ) : ℝ) ≤ ((a * M_num : ℕ) : ℝ) := by
        exact_mod_cast hS2_nat
      push_cast at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg r)
      calc (D : ℝ) * ∑ x ∈ P, ((fib p x.1 S x.2).card : ℝ) ^ 2
          = (r : ℝ) * ((N : ℝ) * ∑ x ∈ P, ((fib p x.1 S x.2).card : ℝ) ^ 2) := by
            push_cast [D]; ring
        _ ≤ (r : ℝ) * ((a : ℝ) * (M_num : ℝ)) := h2
        _ = (r : ℝ) * (a : ℝ) * (M_num : ℝ) := by ring
    have hL_diffr : ((p : ℝ) - 1) * ∑ x ∈ P, ((fib p x.1 S x.2).card : ℝ) -
          ∑ x ∈ P, ((fib p x.1 S x.2).card : ℝ) ^ 2 ≤
        ((p : ℝ) - 1) * ∑ x ∈ P, l x := by
      have heq : ((p : ℝ) - 1) * ∑ x ∈ P, ((fib p x.1 S x.2).card : ℝ) -
            ∑ x ∈ P, ((fib p x.1 S x.2).card : ℝ) ^ 2 =
          ∑ x ∈ P, ((fib p x.1 S x.2).card : ℝ) * ((p : ℝ) - 1 - ((fib p x.1 S x.2).card : ℝ)) := by
        simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun x _ => by ring
      rw [heq, Finset.mul_sum]
      exact Finset.sum_le_sum fun x _ => light_sum_bound hp1 (hn_le x.1 x.2)
    have hCSr : (∑ x ∈ P, l x) ^ 2 ≤ (∑ x ∈ P, c x) * ∑ x ∈ P, ((fib p x.1 S x.2).card : ℝ) ^ 2 := by
      have hcs0 := Finset.sum_mul_sq_le_sq_mul_sq P c l
      have hcl : ∑ x ∈ P, c x * l x = ∑ x ∈ P, l x := by
        refine Finset.sum_congr rfl fun x _ => ?_
        dsimp only [c, l]; split_ifs <;> ring
      have hc2 : ∑ x ∈ P, c x ^ 2 = ∑ x ∈ P, c x := by
        refine Finset.sum_congr rfl fun x _ => ?_
        dsimp only [c]; split_ifs <;> ring
      have hl2 : ∑ x ∈ P, l x ^ 2 ≤ ∑ x ∈ P, ((fib p x.1 S x.2).card : ℝ) ^ 2 := by
        refine Finset.sum_le_sum fun x _ => ?_
        dsimp only [l]; split_ifs
        · exact le_rfl
        · simp
      rw [hcl, hc2] at hcs0
      have hCnn : 0 ≤ ∑ x ∈ P, c x := Finset.sum_nonneg fun x _ => by
        dsimp only [c]; split_ifs <;> norm_num
      exact hcs0.trans (mul_le_mul_of_nonneg_left hl2 hCnn)
    have h2Cr : 2 * ∑ x ∈ P, c x ≤ (Gsum_nat : ℝ) := by
      have h2nat : 2 * (∑ x ∈ P, if 1 ≤ (fib p x.1 S x.2).card ∧ (fib p x.1 S x.2).card ≤ p - 2
            then 1 else 0) ≤ Gsum_nat := by
        dsimp only [P, Gsum_nat]
        rw [Finset.mul_sum, Finset.sum_product]
        refine Finset.sum_le_sum fun i _ => ?_
        exact Finset.sum_le_sum fun y _ => light_card_le_fib_gain (hn_le i y)
      have h2r : ((2 * ∑ x ∈ P, if 1 ≤ (fib p x.1 S x.2).card ∧ (fib p x.1 S x.2).card ≤ p - 2
            then 1 else 0 : ℕ) : ℝ) ≤ (Gsum_nat : ℝ) := by exact_mod_cast h2nat
      have hCeq : ∑ x ∈ P, c x = ((∑ x ∈ P, if 1 ≤ (fib p x.1 S x.2).card ∧
            (fib p x.1 S x.2).card ≤ p - 2 then 1 else 0 : ℕ) : ℝ) := by
        simp only [c, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      rw [hCeq]
      push_cast at h2r ⊢
      exact h2r
    have hMreal : (M_num : ℝ) ≤ (D : ℝ) * ((p : ℝ) - 1) := by
      have hle : M_num ≤ D * (p - 1) := by rw [mul_comm]; exact hM.le
      have h1 : (M_num : ℝ) ≤ ((D * (p - 1) : ℕ) : ℝ) := by exact_mod_cast hle
      push_cast [Nat.cast_sub hp1] at h1
      exact h1
    have hCnn : 0 ≤ ∑ x ∈ P, c x := Finset.sum_nonneg fun x _ => by
      dsimp only [c]; split_ifs <;> norm_num
    have hcs_real := cauchy_schwarz_real_aux
      (by exact_mod_cast hR : (0 : ℝ) < r) (by exact_mod_cast hS_pos : (0 : ℝ) < a)
      (Nat.cast_nonneg D) (Nat.cast_nonneg M_num) hMreal hS1r hDS2r hL_diffr hCSr hCnn h2Cr
    have hcross : r * (2 * (D * (p - 1) - M_num) ^ 2 * a) ≤
        ((p - 1) ^ 2 * M_num * D) * Gsum_nat := by
      have hMnat : M_num ≤ D * (p - 1) := by rw [mul_comm]; exact hM.le
      have hfinal_real : ((r * (2 * (D * (p - 1) - M_num) ^ 2 * a) : ℕ) : ℝ) ≤
          (((p - 1) ^ 2 * M_num * D * Gsum_nat : ℕ) : ℝ) := by
        push_cast [Nat.cast_sub hp1, Nat.cast_sub hMnat]
        exact hcs_real
      exact_mod_cast hfinal_real
    apply Nat.le_of_mul_le_mul_left _ hpos_den
    calc ((p - 1) ^ 2 * M_num * D) *
          (r * ((2 * (D * (p - 1) - M_num) ^ 2 * a) / ((p - 1) ^ 2 * M_num * D)))
        = r * (((p - 1) ^ 2 * M_num * D) *
            ((2 * (D * (p - 1) - M_num) ^ 2 * a) / ((p - 1) ^ 2 * M_num * D))) := by ring
      _ ≤ r * (2 * (D * (p - 1) - M_num) ^ 2 * a) := Nat.mul_le_mul_left r (Nat.mul_div_le _ _)
      _ ≤ ((p - 1) ^ 2 * M_num * D) * Gsum_nat := hcross
  · simp

private lemma step_growth_g2 (p : ℕ) [Fact p.Prime] (hp8 : 8 ≤ p)
    (R : Finset (ZMod p)) (hR : 1 ≤ R.card)
    (S : Finset (Fin 3 → ZMod p)) :
    let N := p ^ 3
    let r := R.card
    let a := S.card
    r * ((8 * (r - 2) * a * (N - a)) / (r * N * p)) ≤
      ∑ i ∈ R, ∑ y : ZMod p × ZMod p,
        if (fib p i S y).card = 0 then 0 else min 2 (p - (fib p i S y).card) := by
  intro N r a
  by_cases hr2 : r < 2
  · have : r - 2 = 0 := by omega
    simp [this]
  · have hr2' : 2 ≤ r := by omega
    have hp1 : 1 ≤ p := by omega
    have hp_pos : 0 < p := by omega
    have hr_le : r ≤ p := by simpa [r, ZMod.card] using (Finset.card_le_univ R)
    have hr2p : r ≤ 2 * p := by omega
    have hr2p_gt : 2 * p > r := by omega
    have ha_le : a ≤ N := by simpa [a, N, ZMod.card] using (Finset.card_le_univ S)
    have hpos_den : 0 < r * N * p := by dsimp [N]; positivity
    have hn_le : ∀ i (y : ZMod p × ZMod p), (fib p i S y).card ≤ p := fun i y => by
      simpa [ZMod.card] using (Finset.card_le_univ (fib p i S y))
    have hS1_nat : ∑ i ∈ R, ∑ y : ZMod p × ZMod p, (fib p i S y).card = r * a := by
      have hconst : ∀ i ∈ R, ∑ y : ZMod p × ZMod p, (fib p i S y).card = a := fun i _ =>
        (card_eq_sum_fib i S).symm
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
      rfl
    have hid : ∑ i ∈ R, ∑ y : ZMod p × ZMod p, (fib p i S y).card * (p - (fib p i S y).card) +
          ∑ i ∈ R, ∑ y : ZMod p × ZMod p, (fib p i S y).card * ((fib p i S y).card - 1) =
        r * (p - 1) * a := by
      rw [← Finset.sum_add_distrib]
      have hterm : ∀ i ∈ R, (∑ y : ZMod p × ZMod p, (fib p i S y).card * (p - (fib p i S y).card)) +
              (∑ y : ZMod p × ZMod p, (fib p i S y).card * ((fib p i S y).card - 1)) =
          ∑ y : ZMod p × ZMod p, (p - 1) * (fib p i S y).card := by
        intro i _
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun y _ => ?_
        rcases Nat.eq_zero_or_pos (fib p i S y).card with h0 | hpos
        · simp [h0]
        · zify [hn_le i y, hpos, hp1]; ring
      rw [Finset.sum_congr rfl hterm]
      simp only [← Finset.mul_sum]
      rw [hS1_nat]
      ring
    have hfb := fourier_bound R S
    change N * ∑ i ∈ R, ∑ y : ZMod p × ZMod p, (fib p i S y).card * ((fib p i S y).card - 1) ≤
      r * (p - 1) * a ^ 2 + (if 2 * p > r then (2 * p - r) * a * (N - a) else 0) at hfb
    simp only [hr2p_gt, ↓reduceIte] at hfb
    have hdiff_nat := method2_alg_aux hp1 hr2' ha_le hr2p hid hfb
    let Gsum_nat : ℕ := ∑ i ∈ R, ∑ y : ZMod p × ZMod p,
      if (fib p i S y).card = 0 then 0 else min 2 (p - (fib p i S y).card)
    have hpt2 : 8 * ∑ i ∈ R, ∑ y : ZMod p × ZMod p,
          (fib p i S y).card * (p - (fib p i S y).card) ≤
        p ^ 2 * Gsum_nat := by
      dsimp only [Gsum_nat]
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun y _ => ?_
      simpa [Nat.mul_assoc] using method2_pointwise hp8 (hn_le i y)
    have hcross2 : r * (8 * (r - 2) * a * (N - a)) ≤ (r * N * p) * Gsum_nat := by
      have hp_mul : p * (r * (8 * (r - 2) * a * (N - a))) ≤ p * ((r * N * p) * Gsum_nat) := by
        calc p * (r * (8 * (r - 2) * a * (N - a)))
            = r * (8 * ((r - 2) * p * a * (N - a))) := by ring
          _ ≤ r * (8 * (N * ∑ i ∈ R, ∑ y : ZMod p × ZMod p,
                (fib p i S y).card * (p - (fib p i S y).card))) :=
              Nat.mul_le_mul_left r (Nat.mul_le_mul_left 8 hdiff_nat)
          _ = r * N * (8 * ∑ i ∈ R, ∑ y : ZMod p × ZMod p,
                (fib p i S y).card * (p - (fib p i S y).card)) := by ring
          _ ≤ r * N * (p ^ 2 * Gsum_nat) := Nat.mul_le_mul_left (r * N) hpt2
          _ = p * ((r * N * p) * Gsum_nat) := by ring
      exact Nat.le_of_mul_le_mul_left hp_mul hp_pos
    apply Nat.le_of_mul_le_mul_left _ hpos_den
    calc (r * N * p) * (r * ((8 * (r - 2) * a * (N - a)) / (r * N * p)))
        = r * ((r * N * p) * ((8 * (r - 2) * a * (N - a)) / (r * N * p))) := by ring
      _ ≤ r * (8 * (r - 2) * a * (N - a)) := Nat.mul_le_mul_left r (Nat.mul_div_le _ _)
      _ ≤ (r * N * p) * Gsum_nat := hcross2

private lemma step_growth (p : ℕ) [Fact p.Prime] (hp8 : 8 ≤ p)
    (R : Finset (ZMod p)) (hR : 1 ≤ R.card)
    (Ai : ZMod p → Finset (ZMod p)) (hAi : ∀ i, (Ai i).card = 3)
    (S : Finset (Fin 3 → ZMod p)) (hS_pos : 0 < S.card) :
    ∃ i ∈ R, recStepFast p (p ^ 3) R.card S.card ≤
      (S + (Ai i).image (fun g => g • vec3 p i)).card := by
  let N : ℕ := p ^ 3
  let r : ℕ := R.card
  let a : ℕ := S.card
  let T : ZMod p → Finset (Fin 3 → ZMod p) := fun i => (Ai i).image (fun g => g • vec3 p i)
  have hTne : ∀ i, (T i).Nonempty := fun i => (Finset.card_pos.mp (by rw [hAi i]; omega)).image _
  by_cases hahalf : a > N / 2
  · rcases Finset.card_pos.mp hR with ⟨i, hi⟩
    refine ⟨i, hi, ?_⟩
    have hrec : recStepFast p N r a = a := by unfold recStepFast; simp [hahalf]
    change recStepFast p N r a ≤ (S + T i).card
    rw [hrec]
    exact card_le_card_add_of_nonempty S (T i) (hTne i)
  · have hrec : recStepFast p N r a = a + max
        (if r * N + r * (p - 1) * a + (if 2 * p > r then (2 * p - r) * (N - a) else 0) < (p - 1) * (r * N)
         then (2 * ((r * N) * (p - 1) - (r * N + r * (p - 1) * a +
            (if 2 * p > r then (2 * p - r) * (N - a) else 0))) ^ 2 * a) /
            ((p - 1) ^ 2 * (r * N + r * (p - 1) * a +
            (if 2 * p > r then (2 * p - r) * (N - a) else 0)) * (r * N)) else 0)
        ((8 * (r - 2) * a * (N - a)) / (r * N * p)) := by
      unfold recStepFast; simp only [hahalf, ↓reduceIte]
    have hrec' : recStepFast p (p ^ 3) R.card S.card = recStepFast p N r a := rfl
    rw [hrec', hrec]
    let G : ZMod p → ℕ := fun i =>
      ∑ y : ZMod p × ZMod p, if (fib p i S y).card = 0 then 0 else min 2 (p - (fib p i S y).card)
    have hG_le : ∀ i : ZMod p, a + G i ≤ (S + T i).card := fun i => by
      change S.card + G i ≤ (S + T i).card
      rw [card_eq_sum_fib i S, card_eq_sum_fib i (S + T i), ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun y _ => cauchy_davenport_fib i S (Ai i) (hAi i) y
    have hrg1 := step_growth_g1 p hp8 R hR S hS_pos
    have hrg2 := step_growth_g2 p hp8 R hR S
    set m := max
      (if r * N + r * (p - 1) * a + (if 2 * p > r then (2 * p - r) * (N - a) else 0) < (p - 1) * (r * N)
       then (2 * ((r * N) * (p - 1) - (r * N + r * (p - 1) * a +
          (if 2 * p > r then (2 * p - r) * (N - a) else 0))) ^ 2 * a) /
          ((p - 1) ^ 2 * (r * N + r * (p - 1) * a +
          (if 2 * p > r then (2 * p - r) * (N - a) else 0)) * (r * N)) else 0)
      ((8 * (r - 2) * a * (N - a)) / (r * N * p))
    have havg : r * m ≤ ∑ i ∈ R, G i := by
      rcases le_total
        (if r * N + r * (p - 1) * a + (if 2 * p > r then (2 * p - r) * (N - a) else 0) < (p - 1) * (r * N)
         then (2 * ((r * N) * (p - 1) - (r * N + r * (p - 1) * a +
            (if 2 * p > r then (2 * p - r) * (N - a) else 0))) ^ 2 * a) /
            ((p - 1) ^ 2 * (r * N + r * (p - 1) * a +
            (if 2 * p > r then (2 * p - r) * (N - a) else 0)) * (r * N)) else 0)
        ((8 * (r - 2) * a * (N - a)) / (r * N * p)) with hle | hle
      · rw [show m = (8 * (r - 2) * a * (N - a)) / (r * N * p) from max_eq_right hle]; exact hrg2
      · rw [show m = if r * N + r * (p - 1) * a + (if 2 * p > r then (2 * p - r) * (N - a) else 0) < (p - 1) * (r * N)
            then (2 * ((r * N) * (p - 1) - (r * N + r * (p - 1) * a +
               (if 2 * p > r then (2 * p - r) * (N - a) else 0))) ^ 2 * a) /
               ((p - 1) ^ 2 * (r * N + r * (p - 1) * a +
               (if 2 * p > r then (2 * p - r) * (N - a) else 0)) * (r * N)) else 0 from max_eq_left hle]
        exact hrg1
    have exists_ge : ∃ i ∈ R, m ≤ G i := by
      by_contra hnone
      push Not at hnone
      have hm_pos : 0 < m := by
        rcases Finset.card_pos.mp hR with ⟨i₀, hi₀⟩
        have := hnone i₀ hi₀
        omega
      have hle : ∑ i ∈ R, G i ≤ r * (m - 1) := by
        calc ∑ i ∈ R, G i
            ≤ ∑ _ ∈ R, (m - 1) := Finset.sum_le_sum fun i hi => Nat.le_pred_of_lt (hnone i hi)
          _ = r * (m - 1) := by rw [Finset.sum_const, nsmul_eq_mul]; rfl
      have hlt : r * (m - 1) < r * m :=
        Nat.mul_lt_mul_of_pos_left (Nat.sub_lt hm_pos Nat.one_pos) hR
      omega
    rcases exists_ge with ⟨i, hi, hiG⟩
    exact ⟨i, hi, Nat.le_trans (Nat.add_le_add_left hiG a) (hG_le i)⟩

private lemma inductive_run (p : ℕ) [Fact p.Prime] (hp8 : 8 ≤ p)
    (Ai : ZMod p → Finset (ZMod p)) (hAi : ∀ i, (Ai i).card = 3)
    (I : Finset (ZMod p)) (half : ℕ) (hI : I.card = half) :
    ∀ (n s a : ℕ), 0 < a → s + n < half →
      ∀ J ⊆ I, J.card = s → a ≤ (J.sum (fun i => (Ai i).image (fun g => g • vec3 p i))).card →
        ∃ K ⊆ I, K.card = s + n ∧
          recRun p (p ^ 3) half s n a ≤ (K.sum (fun i => (Ai i).image (fun g => g • vec3 p i))).card := by
  intro n
  induction n with
  | zero =>
    intro s a _ _ J hJI hJs haJ
    exact ⟨J, hJI, by simp [hJs], by simpa [recRun] using haJ⟩
  | @succ n ih =>
    intro s a ha_pos hsn J hJI hJs haJ
    let T : ZMod p → Finset (Fin 3 → ZMod p) := fun i => (Ai i).image (fun g => g • vec3 p i)
    obtain ⟨S', hS'sub, hS'card⟩ := Finset.exists_subset_card_eq haJ
    have hRcard : (I \ J).card = half - s := by
      rw [Finset.card_sdiff_of_subset hJI, hI, hJs]
    have hRpos : 1 ≤ (I \ J).card := by omega
    obtain ⟨i, hiR, hstep⟩ := step_growth p hp8 (I \ J) hRpos Ai hAi S' (by omega)
    rw [hS'card, hRcard] at hstep
    have hiI : i ∈ I := (Finset.mem_sdiff.mp hiR).1
    have hiJ : i ∉ J := (Finset.mem_sdiff.mp hiR).2
    let J' : Finset (ZMod p) := insert i J
    have hJ'I : J' ⊆ I := Finset.insert_subset_iff.mpr ⟨hiI, hJI⟩
    have hJ'card : J'.card = s + 1 := by rw [Finset.card_insert_of_notMem hiJ, hJs]
    let a' : ℕ := recStepFast p (p ^ 3) (half - s) a
    have ha'pos : 0 < a' := Nat.lt_of_lt_of_le ha_pos (recStepFast_ge_self _ _ _ _)
    have ha'le : a' ≤ (J'.sum T).card := by
      have hsum : J'.sum T = J.sum T + T i := by
        rw [Finset.sum_insert hiJ, add_comm]
      have hsub : S' + T i ⊆ J'.sum T := by
        rw [hsum]
        exact Finset.add_subset_add_right hS'sub
      exact hstep.trans (Finset.card_le_card hsub)
    obtain ⟨K, hKI, hKcard, hKsum⟩ := ih (s + 1) a' ha'pos (by omega) J' hJ'I hJ'card ha'le
    exact ⟨K, hKI, by omega, by simpa [recRun, a'] using hKsum⟩

private lemma card_sum_le_of_subset {p : ℕ} [Fact p.Prime]
    (T : ZMod p → Finset (Fin 3 → ZMod p))
    (hT : ∀ i, (T i).Nonempty) {J I : Finset (ZMod p)} (hJI : J ⊆ I) :
    (J.sum T).card ≤ (I.sum T).card := by
  have hne : ((I \ J).sum T).Nonempty := by
    choose g hg using hT
    exact ⟨∑ i ∈ I \ J, g i, (mem_finset_sum_T T).mpr ⟨g, fun i _ => hg i, rfl⟩⟩
  rw [← Finset.sdiff_union_of_subset hJI, Finset.sum_union disjoint_sdiff_self_left, add_comm]
  exact card_le_card_add_of_nonempty (J.sum T) ((I \ J).sum T) hne

private lemma large_half_sum_251 (Ai : ZMod 251 → Finset (ZMod 251))
    (hAi : ∀ i, (Ai i).card = 3) (I : Finset (ZMod 251)) (hI : I.card = 125) :
    251 ^ 3 / 2 < (I.sum (fun i => (Ai i).image (fun g => g • vec3 251 i))).card := by
  have : Fact (Nat.Prime 251) := ⟨by norm_num⟩
  let T : ZMod 251 → Finset (Fin 3 → ZMod 251) := fun i => (Ai i).image (fun g => g • vec3 251 i)
  have hTne : ∀ i, (T i).Nonempty := fun i => (Finset.card_pos.mp (by rw [hAi i]; omega)).image _
  obtain ⟨J₀, hJ₀I, hJ₀card⟩ := Finset.exists_subset_card_eq (show 3 ≤ I.card by omega)
  obtain ⟨i₁, i₂, i₃, h12, h13, h23, hJ₀eq⟩ := Finset.card_eq_three.mp hJ₀card
  have hJ₀_sum : (J₀.sum T).card = 27 := by
    have hsum_eq : J₀.sum T = T i₁ + T i₂ + T i₃ := by
      rw [hJ₀eq, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton, add_assoc]
      · simp [h23]
      · simp [h12, h13]
    rw [hsum_eq]
    have himg : T i₁ + T i₂ + T i₃ =
        (Ai i₁ ×ˢ Ai i₂ ×ˢ Ai i₃).image (fun c => c.1 • vec3 251 i₁ + c.2.1 • vec3 251 i₂ + c.2.2 • vec3 251 i₃) := by
      ext x
      simp only [T, Finset.mem_add, Finset.mem_image, Finset.mem_product]
      constructor
      · rintro ⟨u, ⟨v, ⟨g₁, hg₁, rfl⟩, w, ⟨g₂, hg₂, rfl⟩, rfl⟩, z, ⟨g₃, hg₃, rfl⟩, rfl⟩
        exact ⟨⟨g₁, g₂, g₃⟩, ⟨hg₁, hg₂, hg₃⟩, rfl⟩
      · rintro ⟨⟨g₁, g₂, g₃⟩, ⟨hg₁, hg₂, hg₃⟩, rfl⟩
        exact ⟨g₁ • vec3 251 i₁ + g₂ • vec3 251 i₂, ⟨g₁ • vec3 251 i₁, ⟨g₁, hg₁, rfl⟩,
          g₂ • vec3 251 i₂, ⟨g₂, hg₂, rfl⟩, rfl⟩, g₃ • vec3 251 i₃, ⟨g₃, hg₃, rfl⟩, rfl⟩
    rw [himg, Finset.card_image_of_injective _ (vandermonde3_inj h12 h13 h23),
      Finset.card_product, Finset.card_product, hAi i₁, hAi i₂, hAi i₃]
  obtain ⟨K, hKI, _, hKsum⟩ := inductive_run 251 (by norm_num) Ai hAi I 125 hI 117 3 27
    (by norm_num) (by norm_num) J₀ hJ₀I hJ₀card hJ₀_sum.ge
  have hle : (K.sum T).card ≤ (I.sum T).card := card_sum_le_of_subset T hTne hKI
  exact lt_of_lt_of_le recRun_251 (hKsum.trans hle)

private lemma exists_avoiding_poly_251 (forbidden : ZMod 251 → Finset (ZMod 251))
    (hforb : ∀ i, (forbidden i).card = 248) :
    ∃ f : Polynomial (ZMod 251), f.natDegree ≤ 247 ∧ ∀ i, f.eval i ∉ forbidden i := by
  have : Fact (Nat.Prime 251) := ⟨by norm_num⟩
  let Ai : ZMod 251 → Finset (ZMod 251) := fun i => Finset.univ \ forbidden i
  have hAi : ∀ i, (Ai i).card = 3 := fun i => by
    have hdisj : Disjoint (Ai i) (forbidden i) := disjoint_sdiff_self_left
    have hunion : Ai i ∪ forbidden i = Finset.univ := Finset.sdiff_union_of_subset (Finset.subset_univ _)
    have hc := congr_arg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_univ, ZMod.card, hforb i] at hc
    omega
  let T : ZMod 251 → Finset (Fin 3 → ZMod 251) := fun i => (Ai i).image (fun g => g • vec3 251 i)
  have hTne : ∀ i, (T i).Nonempty := fun i => (Finset.card_pos.mp (by rw [hAi i]; omega)).image _
  obtain ⟨I₁, _, hI₁⟩ := Finset.exists_subset_card_eq
    (show 125 ≤ (Finset.univ : Finset (ZMod 251)).card by rw [Finset.card_univ, ZMod.card]; norm_num)
  let I₂ : Finset (ZMod 251) := Finset.univ \ I₁
  have hI₂_ge : 125 ≤ I₂.card := by
    have hdisj : Disjoint I₂ I₁ := disjoint_sdiff_self_left
    have hunion : I₂ ∪ I₁ = Finset.univ := Finset.sdiff_union_of_subset (Finset.subset_univ _)
    have hc := congr_arg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_univ, ZMod.card, hI₁] at hc
    omega
  obtain ⟨I₂', hI₂'sub, hI₂'card⟩ := Finset.exists_subset_card_eq hI₂_ge
  have hS₁ : 251 ^ 3 / 2 < (I₁.sum T).card := large_half_sum_251 Ai hAi I₁ hI₁
  have hS₂ : 251 ^ 3 / 2 < (I₂.sum T).card :=
    lt_of_lt_of_le (large_half_sum_251 Ai hAi I₂' hI₂'card) (card_sum_le_of_subset T hTne hI₂'sub)
  let S₂neg : Finset (Fin 3 → ZMod 251) := (I₂.sum T).image Neg.neg
  have hS₂neg : S₂neg.card = (I₂.sum T).card := Finset.card_image_of_injective _ neg_injective
  have hnot_disj : ¬ Disjoint (I₁.sum T) S₂neg := by
    intro hdisj
    have hc := Finset.card_union_of_disjoint hdisj
    have hle : (I₁.sum T ∪ S₂neg).card ≤ 251 ^ 3 := by
      simpa [ZMod.card] using (Finset.card_le_univ (I₁.sum T ∪ S₂neg))
    omega
  rw [Finset.not_disjoint_iff] at hnot_disj
  rcases hnot_disj with ⟨s₁, hs₁, hs₂⟩
  simp only [S₂neg, Finset.mem_image] at hs₂
  rcases hs₂ with ⟨s₂, hs₂, hs_eq⟩
  have huniv : Finset.univ = I₁ ∪ I₂ := by
    rw [Finset.union_comm]
    exact (Finset.sdiff_union_of_subset (Finset.subset_univ _)).symm
  have hdisj12 : Disjoint I₁ I₂ := disjoint_sdiff_self_right
  have h0_mem : (0 : Fin 3 → ZMod 251) ∈ (Finset.univ : Finset (ZMod 251)).sum T := by
    rw [huniv, Finset.sum_union hdisj12, Finset.mem_add]
    exact ⟨s₁, hs₁, s₂, hs₂, by rw [← hs_eq, neg_add_cancel]⟩
  obtain ⟨gvec, hgvec, hgvec_sum⟩ := (mem_finset_sum_T T).mp h0_mem
  have hpick : ∀ i : ZMod 251, ∃ g ∈ Ai i, g • vec3 251 i = gvec i := fun i => by
    simpa [T, Finset.mem_image] using hgvec i (Finset.mem_univ i)
  choose g hgA hg_eq using hpick
  have hforb_g : ∀ i, g i ∉ forbidden i := fun i => (Finset.mem_sdiff.mp (hgA i)).2
  have hsum_g : ∑ i : ZMod 251, g i • vec3 251 i = 0 := by
    simpa [hg_eq] using hgvec_sum
  exact lagrange_poly_of_sum_eq_zero (by norm_num) forbidden g hforb_g hsum_g

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_498708.main) := by
  intro hmain
  have : Fact (Nat.Prime 251) := ⟨by norm_num⟩
  have hleast := hmain 251 248 (by norm_num)
  have hle : 248 ≤ 247 := hleast.2 exists_avoiding_poly_251
  omega
