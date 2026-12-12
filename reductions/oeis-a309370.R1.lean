import OMAStatements.S_oeis_a309370

namespace OMA.R_oeis_a309370_R1

open OMA.S_oeis_a309370
open scoped BigOperators Asymptotics

private theorem ternarySumInjective (n : ℕ) {a b : Fin n → ℕ}
    (ha : ∀ i, a i < 3) (hb : ∀ i, b i < 3)
    (h : (∑ i : Fin n, 3 ^ (i : ℕ) * a i) = ∑ i : Fin n, 3 ^ (i : ℕ) * b i) : a = b := by
  induction n with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    simp only [Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_mul, Fin.val_succ,
      pow_succ', mul_assoc, ← Finset.mul_sum] at h
    have h₀ : a 0 = b 0 := by
      have am := ha 0
      have bm := hb 0
      omega
    have rest : (∑ i : Fin n, 3 ^ (i : ℕ) * a i.succ) = ∑ i : Fin n, 3 ^ (i : ℕ) * b i.succ := by
      omega
    have eq := ih (a := fun i => a i.succ) (b := fun i => b i.succ) (fun i => ha i.succ)
      (fun i => hb i.succ) rest
    funext i
    exact Fin.cases h₀ (fun j => congrFun eq j) i

private theorem sum_eq_iff {n : ℕ} (a b c d : Fin n → Fin 2) :
    (∑ i : Fin n, 3 ^ (i : ℕ) * (a i : ℕ)) + (∑ i : Fin n, 3 ^ (i : ℕ) * (b i : ℕ)) =
      (∑ i : Fin n, 3 ^ (i : ℕ) * (c i : ℕ)) + (∑ i : Fin n, 3 ^ (i : ℕ) * (d i : ℕ)) ↔
      ∀ i, (a i : ℕ) + (b i : ℕ) = (c i : ℕ) + (d i : ℕ) := by
  simp only [← Finset.sum_add_distrib, ← Nat.mul_add]
  constructor
  · intro h
    refine congrFun (ternarySumInjective n ?_ ?_ h)
    · intro i
      have aa := (a i).isLt
      have bb := (b i).isLt
      omega
    · intro i
      have cc := (c i).isLt
      have dd := (d i).isLt
      omega
  · intro h
    exact Finset.sum_congr rfl fun i _ => by rw [h i]

private theorem encodeInjective (n : ℕ) :
    Function.Injective (fun a : Fin n → Fin 2 => ∑ i : Fin n, 3 ^ (i : ℕ) * (a i : ℕ)) := by
  intro a b eq
  have same := ternarySumInjective n (a := fun i => (a i : ℕ)) (b := fun i => (b i : ℕ))
    (fun i => (a i).isLt.trans (by decide)) (fun i => (b i).isLt.trans (by decide)) eq
  exact funext fun i => Fin.ext (congrFun same i)

private theorem image_sidon_iff {n : ℕ} (S : Finset (Fin n → Fin 2)) :
    let code := fun a : Fin n → Fin 2 => ∑ i : Fin n, 3 ^ (i : ℕ) * (a i : ℕ)
    let T := S.image code
    IsSidon S ↔ ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, ∀ d ∈ T,
      a + b = c + d → (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  intro code T
  constructor
  · intro sidon a ha b hb c hc d hd sum
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hd
    rcases sidon x hx y hy z hz w hw ((sum_eq_iff x y z w).mp sum) with h | h
    · exact Or.inl ⟨congrArg code h.1, congrArg code h.2⟩
    · exact Or.inr ⟨congrArg code h.1, congrArg code h.2⟩
  · intro sidon a ha b hb c hc d hd sum
    rcases sidon (code a) (Finset.mem_image_of_mem _ ha) (code b) (Finset.mem_image_of_mem _ hb)
      (code c) (Finset.mem_image_of_mem _ hc) (code d) (Finset.mem_image_of_mem _ hd)
      ((sum_eq_iff a b c d).mpr sum) with h | h
    · exact Or.inl ⟨encodeInjective n h.1, encodeInjective n h.2⟩
    · exact Or.inr ⟨encodeInjective n h.1, encodeInjective n h.2⟩

/-- Lower bound via integer Sidon sets with only 0 and 1 as ternary digits. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop,
    ∃ T : Finset ℕ,
      (∀ x ∈ T, ∃ v : Fin n → Fin 2, (∑ i : Fin n, 3 ^ (i : ℕ) * (v i : ℕ)) = x) ∧
      (∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, ∀ d ∈ T,
        a + b = c + d → (a = c ∧ b = d) ∨ (a = d ∧ b = c)) ∧
      1 - ε ≤ (T.card : ℝ) / (2 : ℝ) ^ ((n : ℝ) / 2 + 1)

/-- Upper bound for integer Sidon sets with only 0 and 1 as ternary digits. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop,
    ∀ T : Finset ℕ,
      (∀ x ∈ T, ∃ v : Fin n → Fin 2, (∑ i : Fin n, 3 ^ (i : ℕ) * (v i : ℕ)) = x) →
      (∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, ∀ d ∈ T,
        a + b = c + d → (a = c ∧ b = d) ∨ (a = d ∧ b = c)) →
      (T.card : ℝ) / (2 : ℝ) ^ ((n : ℝ) / 2 + 1) ≤ 1 + ε

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a309370.main := by
  intro lower upper
  have positive (n : ℕ) : 0 < (2 : ℝ) ^ ((n : ℝ) / 2 + 1) := by positivity
  apply (Asymptotics.isEquivalent_iff_tendsto_one
    (Filter.Eventually.of_forall fun n => (positive n).ne')).mpr
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [lower (ε / 2) (by positivity), upper (ε / 2) (by positivity)] with n hlow hupp
  let code := fun a : Fin n → Fin 2 => ∑ i : Fin n, 3 ^ (i : ℕ) * (a i : ℕ)
  have cardImage (S : Finset (Fin n → Fin 2)) : (S.image code).card = S.card :=
    Finset.card_image_of_injective _ (encodeInjective n)
  have lb : 1 - ε / 2 ≤ (maxSidonSize n : ℝ) / (2 : ℝ) ^ ((n : ℝ) / 2 + 1) := by
    obtain ⟨T, digits, sidon, bound⟩ := hlow
    let S : Finset (Fin n → Fin 2) := Finset.univ.filter (fun x => code x ∈ T)
    have image : S.image code = T := by
      ext x
      simp only [Finset.mem_image, S, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨v, hv, eq⟩ => eq ▸ hv, ?_⟩
      intro hx
      obtain ⟨v, eq⟩ := digits x hx
      change code v = x at eq
      exact ⟨v, eq.symm ▸ hx, eq⟩
    have good : IsSidon S := (image_sidon_iff S).mpr (show ∀ a ∈ S.image code,
      ∀ b ∈ S.image code, ∀ c ∈ S.image code, ∀ d ∈ S.image code,
        a + b = c + d → (a = c ∧ b = d) ∨ (a = d ∧ b = c) from image ▸ sidon)
    have leMax : S.card ≤ maxSidonSize n := by
      unfold maxSidonSize
      exact Finset.le_sup (f := Finset.card) (b := S)
        (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), good⟩)
    rw [← image, cardImage] at bound
    exact bound.trans (div_le_div_of_nonneg_right (by exact_mod_cast leMax) (positive n).le)
  have ub : (maxSidonSize n : ℝ) / (2 : ℝ) ^ ((n : ℝ) / 2 + 1) ≤ 1 + ε / 2 := by
    rw [div_le_iff₀ (positive n)]
    by_contra! ltMax
    have bound (S : Finset (Fin n → Fin 2)) (hS : IsSidon S) : S.card < maxSidonSize n := by
      have h := hupp (S.image code)
        (fun x hx => (Finset.mem_image.mp hx).imp fun _ hp => hp.2)
        ((image_sidon_iff S).mp hS)
      rw [cardImage, div_le_iff₀ (positive n)] at h
      exact_mod_cast h.trans_lt ltMax
    have pick : ∃ S ∈ (Finset.univ : Finset (Fin n → Fin 2)).powerset.filter IsSidon,
        maxSidonSize n = S.card := by
      unfold maxSidonSize
      exact Finset.exists_mem_eq_sup _ ⟨∅, by simp [IsSidon]⟩ Finset.card
    obtain ⟨S, hS, heq⟩ := pick
    exact (bound S (Finset.mem_filter.mp hS).2).ne heq.symm
  change dist ((maxSidonSize n : ℝ) / (2 : ℝ) ^ ((n : ℝ) / 2 + 1)) 1 < ε
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end OMA.R_oeis_a309370_R1
