import OMAReductions.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
# Twin-prime-power differences in the remaining balanced-block problem

The Stanton–Sprott construction uses signs on the product of the two
additive field groups. Bordering their translates yields a matrix of
order (q+1)². The other obligation retains every residual order outside
this family. See https://maths.nuigalway.ie/research/Preprints/2009/IRL-GLWY-2009-003.pdf.
-/

/- Border the translates of a binary difference-set sequence. -/

open scoped BigOperators

namespace HadamardResearch.DifferenceCore

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- A sign sequence of sum minus one and ideal off-peak autocorrelation
gives a real Hadamard matrix on one more point. -/
theorem hadamard (f : G → ℝ) (sign : ∀ x, f x = 1 ∨ f x = -1)
    (mass : ∑ x, f x = -1)
    (off : ∀ t ≠ 0, ∑ x, f x * f (x+t) = -1) :
    ∃ M, Hadamard.IsHadamard' (n := Fintype.card G + 1) M := by
  classical
  let border (f : G → ℝ) : Option G → Option G → ℝ
    | none, _ => 1
    | some _, none => 1
    | some x, some y => f (x-y)
  let e : Fin (Fintype.card G + 1) ≃ Option G :=
    (Fintype.equivFinOfCardEq (by simp)).symm
  have entries (x y : Option G) : border f x y ∈ ({1,-1} : Finset ℝ) := by
    cases x with
    | none => simp [border]
    | some x =>
      cases y with
      | none => simp [border]
      | some y => rcases sign (x-y) with h | h <;> simp [border,h]
  have shiftSum (a : G) : (∑ x, f (x-a)) = -1 := by
    exact (Equiv.sum_comp (Equiv.subRight a) f).trans mass
  have mixed (a b : G) (h : a ≠ b) :
      (∑ x, f (x-a) * f (x-b)) = -1 := by
    have hr : (∑ x, f (x-a) * f (x-b)) = ∑ y, f y * f (y+(a-b)) := by
      simpa only [Equiv.subRight_apply, sub_add_sub_cancel] using
        Equiv.sum_comp (Equiv.subRight a) (fun y => f y * f (y+(a-b)))
    exact hr.trans (off _ (sub_ne_zero.mpr h))
  have dot (a b : Option G) : (∑ x, border f x a * border f x b) =
      if a = b then (Fintype.card G : ℝ) + 1 else 0 := by
    by_cases h : a = b
    · subst b
      have sq (x) : border f x a * border f x a = 1 := by
        rcases Finset.mem_insert.mp (entries x a) with h | h
        · simp [h]
        · simp [Finset.mem_singleton.mp h]
      simp [sq]
    · rw [if_neg h, Fintype.sum_option]
      cases a with
      | none =>
        cases b with
        | none => exact (h rfl).elim
        | some b => simp [border, shiftSum]
      | some a =>
        cases b with
        | none => simp [border, shiftSum]
        | some b =>
          have hn : a ≠ b := fun eq => h (congrArg some eq)
          simp [border, mixed a b hn]
  refine ⟨(Matrix.of (border f)).submatrix e e, fun i j => entries _ _, ?_⟩
  ext i j
  rw [Matrix.mul_apply]
  change (∑ k, border f (e k) (e i) * border f (e k) (e j)) = _
  rw [Equiv.sum_comp e (fun x => border f x (e i) * border f x (e j)), dot]
  simp [Matrix.natCast_apply, e.injective.eq_iff]

end HadamardResearch.DifferenceCore

/- Instantiate two finite fields of adjacent odd prime-power orders. -/

namespace HadamardResearch.TwinOrders

theorem with_field {n : ℕ} {P : Prop} (power : IsPrimePow n) (odd : Odd n)
    (build : ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F],
      Fintype.card F = n → ringChar F ≠ 2 → P) : P := by
  classical
  obtain ⟨p, e, hp, pos, he⟩ := (isPrimePow_nat_iff _).mp power
  let : Fact p.Prime := ⟨hp⟩
  let F := GaloisField p e
  let : Fintype F := Fintype.ofFinite F
  have card : Fintype.card F = n := by
    rw [← Nat.card_eq_fintype_card, ← he]
    exact GaloisField.card p e pos.ne'
  apply build F card
  intro h
  have even := FiniteField.even_card_of_char_two h
  rw [card] at even
  obtain ⟨j, hj⟩ := odd
  omega

theorem with_twin_fields {q : ℕ} {P : Prop} (first : IsPrimePow q)
    (second : IsPrimePow (q+2)) (modFour : q % 4 = 1)
    (build : ∀ (F K : Type) [Field F] [Fintype F] [DecidableEq F]
      [Field K] [Fintype K] [DecidableEq K], Fintype.card F = q →
      Fintype.card K = q+2 → ringChar F ≠ 2 → ringChar K ≠ 2 →
      quadraticChar F (-1) = 1 → quadraticChar K (-1) = -1 → P) : P := by
  have hq : Odd q := Nat.odd_iff.mpr (by omega)
  have hr : Odd (q+2) := Nat.odd_iff.mpr (by omega)
  apply with_field first hq
  intro F _ _ _ cf hf
  apply with_field second hr
  intro K _ _ _ ck hk
  apply build F K cf ck hf hk
  · rw [quadraticChar_neg_one hf, cf]
    exact ZMod.χ₄_nat_one_mod_four modFour
  · rw [quadraticChar_neg_one hk, ck]
    exact ZMod.χ₄_nat_three_mod_four (by omega)

end HadamardResearch.TwinOrders

namespace OMA.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1

open scoped BigOperators

/-- A binary difference-set core for twin field sizes and opposite characters at minus one. -/
def H1 : Prop :=
  ∀ (F K : Type) [Field F] [Fintype F] [DecidableEq F] [Field K] [Fintype K] [DecidableEq K],
    Fintype.card K = Fintype.card F + 2 → ringChar F ≠ 2 → ringChar K ≠ 2 →
    quadraticChar F (-1) = 1 → quadraticChar K (-1) = -1 →
    ∃ f : F × K → ℝ, (∀ x, f x = 1 ∨ f x = -1) ∧ (∑ x, f x = -1) ∧
      ∀ t ≠ 0, ∑ x, f x * f (x+t) = -1

def H2 : Prop :=
  ∀ k : ℕ, Odd k → 2 ≤ k → k ≠ 23 → k ≠ 29 →
    ¬ IsPrimePow (4*k-1) → ¬ IsPrimePow (2*k-1) →
    (¬ ∃ q t : ℕ, IsPrimePow q ∧ q % 4 = 3 ∧ 4*k = q^t*(q+1)) →
    (¬ ∃ q : ℕ, IsPrimePow q ∧ Odd q ∧ Nat.Prime (q^2+q+1) ∧ k = q^2+q+1) →
    (¬ ∃ q : ℕ, IsPrimePow q ∧ Odd q ∧ IsPrimePow (2*k+1) ∧ k = q^2+q+1) →
    (¬ ∃ q : ℕ, IsPrimePow q ∧ IsPrimePow (q+2) ∧ q % 4 = 1 ∧ 4*k=(q+1)^2) →
    ∃ B : Fin (4*k-5) → Finset (Fin (4*k)),
      (∀ i, (B i).card = 2*k) ∧
      (∀ i j, i ≠ j → ((B i) ∩ (B j)).card = k)

/-- A genuine instance outside the earlier projective, tower and Paley cases. -/
theorem witness_2601 :
    Odd 2601 ∧ 2 ≤ 2601 ∧ 2601 ≠ 23 ∧ 2601 ≠ 29 ∧
    ¬ IsPrimePow (4*2601-1) ∧ ¬ IsPrimePow (2*2601-1) ∧
    (¬ ∃ q t : ℕ, IsPrimePow q ∧ q % 4 = 3 ∧ 4*2601=q^t*(q+1)) ∧
    (¬ ∃ q : ℕ, 2601=q^2+q+1) ∧
    (∃ q : ℕ, IsPrimePow q ∧ IsPrimePow (q+2) ∧ q % 4 = 1 ∧ 4*2601=(q+1)^2) := by
  have h4 : ¬ IsPrimePow (4*2601-1) := by decide +kernel
  refine ⟨by decide, by decide, by decide, by decide, h4, by decide +kernel, ?_, ?_, ?_⟩
  · rintro ⟨q,t,hq,hm,ho⟩
    cases t with
    | zero =>
      simp only [pow_zero, one_mul] at ho
      exact h4 (by rwa [show 4*2601-1=q by omega])
    | succ t =>
      change 10404=q^(t+1)*(q+1) at ho
      have hd : q ∣ 10404 := by
        rw [ho]
        exact dvd_mul_of_dvd_left (dvd_pow_self q (by omega : t+1 ≠ 0)) _
      have hs : q+1 ∣ 10404 := by rw [ho]; exact dvd_mul_left .. 
      have le := Nat.le_of_dvd (by decide : 0 < 10404) hd
      have small : q ≤ 102 := by
        have lepow := Nat.le_mul_of_pos_right q (pow_pos (by omega : 0<q) t)
        rw [← pow_succ'] at lepow
        have := Nat.mul_le_mul_right (q+1) lepow
        nlinarith
      have enum : ∀ i : Fin 103, i.val % 4=3 → i.val ∣ 10404 → i.val+1 ∣ 10404 → i.val=3 :=
        by decide +kernel
      have hq3 := enum ⟨q,by omega⟩ hm hd hs
      change q=3 at hq3
      subst q
      have h17 : 17 ∣ 3^(t+1)*(3+1) := ho ▸ (by decide : 17 ∣ 10404)
      rcases (by norm_num : Nat.Prime 17).dvd_mul.mp h17 with h | h
      · exact (by decide : ¬ 17 ∣ 3) ((by norm_num : Nat.Prime 17).dvd_of_dvd_pow h)
      · exact (by decide : ¬ 17 ∣ 4) h
  · rintro ⟨q,hq⟩
    by_cases h : q ≤ 50
    · nlinarith [Nat.mul_self_le_mul_self h]
    · have h' : 51 ≤ q := by omega
      nlinarith [Nat.mul_self_le_mul_self h']
  · exact ⟨101, (by norm_num : Nat.Prime 101).isPrimePow,
      (by norm_num : Nat.Prime 103).isPrimePow, by decide, by decide⟩

theorem main : H1 → H2 → OMA.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro twin rest k odd hk a b c d tower proj primePair
  by_cases fam : ∃ q : ℕ, IsPrimePow q ∧ IsPrimePow (q+2) ∧ q % 4 = 1 ∧ 4*k=(q+1)^2
  · obtain ⟨q, hq, hr, hm, he⟩ := fam
    apply HadamardResearch.TwinOrders.with_twin_fields hq hr hm
    intro F K _ _ _ _ _ _ cf ck hf hh mf mk
    obtain ⟨f,sign,mass,off⟩ := twin F K (by omega) hf hh mf mk
    obtain ⟨M,hM⟩ := HadamardResearch.DifferenceCore.hadamard f sign mass off
    have order : Fintype.card (F × K)+1 = 4*k := by rw [Fintype.card_prod,cf,ck,he]; ring
    have ex : ∃ M, Hadamard.IsHadamard' (n := 4*k) M := order ▸ ⟨M,hM⟩
    obtain ⟨N,hN⟩ := ex
    exact OMA.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1.balanced_of_hadamard _ hk N hN
  · exact rest k odd hk a b c d tower proj primePair fam

end OMA.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1
