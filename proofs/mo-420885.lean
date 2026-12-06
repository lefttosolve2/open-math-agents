import OMAStatements.S_mo_420885

namespace OMAProof
open Finset OMA.S_mo_420885 SubsetProductTransfer

lemma sum_snoc {α M : Type*} [Fintype α] [AddCommMonoid M] {k : ℕ} (f : (Fin (k+1) → α) → M) :
    ∑ a, f a = ∑ a' : Fin k → α, ∑ s : α, f (Fin.snoc a' s) := by
  rw [← (Fin.snocEquiv (fun _ => α)).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  rfl

variable {A : Type*} [Monoid A]

lemma wp_snoc {k : ℕ} (a : Fin k → A) (s : A) (w : Fin k → Bool) (b : Bool) :
    wordProduct (Fin.snoc a s : Fin (k+1) → A) (Fin.snoc w b) =
      if b then wordProduct a w * s else wordProduct a w := by
  simp [wordProduct, Fin.init_snoc]

lemma mult_snoc [Fintype A] [DecidableEq A] {k : ℕ} (a : Fin k → A) (s z : A) :
    SubsetProductTransfer.multiplicity (Fin.snoc a s : Fin (k+1) → A) z =
      SubsetProductTransfer.multiplicity a z + ∑ b ∈ univ.filter (fun b => b*s = z), SubsetProductTransfer.multiplicity a b := by
  unfold SubsetProductTransfer.multiplicity
  rw [sum_snoc]
  simp only [wp_snoc, Fintype.sum_bool, if_true, Bool.false_eq_true, if_false]
  rw [Finset.sum_add_distrib, add_comm]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  rw [Finset.sum_ite_eq]
  simp [Finset.mem_filter]

lemma mult_zero [DecidableEq A] (a : Fin 0 → A) (z : A) : SubsetProductTransfer.multiplicity a z = if 1 = z then 1 else 0 := by
  unfold SubsetProductTransfer.multiplicity
  simp only [Fintype.sum_unique]
  rfl

lemma cap_val (n : ℕ) : (cap n).val = min 2 n := rfl

lemma min2_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ) : ∀ x : ℕ,
    min 2 (x + ∑ i ∈ s, f i) = min 2 (min 2 x + ∑ i ∈ s, min 2 (f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro x; simp
  | insert i s hi ih =>
    intro x
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ← add_assoc, ← add_assoc, ih]
    omega

def profile [DecidableEq A] {k : ℕ} (a : Fin k → A) : Profile A := fun z => cap (SubsetProductTransfer.multiplicity a z)

lemma profile_snoc [Fintype A] [DecidableEq A] {k : ℕ} (a : Fin k → A) (s : A) :
    profile (Fin.snoc a s : Fin (k+1) → A) = advance (profile a) s := by
  funext z
  apply Fin.ext
  simp only [profile, advance, cap_val, mult_snoc]
  exact min2_sum _ _ _

lemma profile_zero [DecidableEq A] (a : Fin 0 → A) : profile a = empty A := by
  funext z
  apply Fin.ext
  simp only [profile, empty, mult_zero, cap_val]
  by_cases h : z = 1
  · subst h; simp
  · rw [if_neg (Ne.symm h), if_neg h]; rfl

lemma weight_eq [Fintype A] [DecidableEq A] (k : ℕ) (c : Profile A) :
    weight k c = (univ.filter (fun a : Fin k → A => profile a = c)).card := by
  induction k generalizing c with
  | zero =>
    simp only [weight, Finset.card_filter]
    rw [Fintype.sum_unique]
    simp [profile_zero]
  | succ k ih =>
    simp only [weight, Finset.card_filter, transition]
    rw [sum_snoc]
    simp only [profile_snoc]
    simp_rw [ih, Finset.card_filter, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_eq_single (profile a)]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · simp

lemma sum_profile [Fintype A] [DecidableEq A] (k : ℕ) (g : Profile A → ℚ) :
    ∑ a : Fin k → A, g (profile a) = ∑ c : Profile A, (weight k c : ℚ) * g c := by
  simp_rw [weight_eq, ← nsmul_eq_mul, ← Finset.sum_const]
  rw [← Finset.sum_fiberwise univ (fun a : Fin k → A => profile a)]
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro a ha
  rw [(Finset.mem_filter.mp ha).2]

lemma hits_eq [Fintype A] [DecidableEq A] {k : ℕ} (a : Fin k → A) : hits a = stateHits (profile a) := by
  unfold hits stateHits profile
  congr 1
  apply Finset.filter_congr
  intro z _
  rw [Fin.ext_iff, cap_val]
  simp

lemma mult_mono [Fintype A] [DecidableEq A] {k : ℕ} (a : Fin k → A) (s z : A) :
    SubsetProductTransfer.multiplicity a z ≤ SubsetProductTransfer.multiplicity (Fin.snoc a s : Fin (k+1) → A) z := by
  rw [mult_snoc]; omega

lemma mult_ge [Fintype A] [DecidableEq A] {k : ℕ} (a : Fin k → A) (s z b : A) (hb : b * s = z) :
    SubsetProductTransfer.multiplicity a z + SubsetProductTransfer.multiplicity a b ≤
      SubsetProductTransfer.multiplicity (Fin.snoc a s : Fin (k+1) → A) z := by
  rw [mult_snoc]
  gcongr
  exact Finset.single_le_sum (f := fun b => SubsetProductTransfer.multiplicity a b) (by simp)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)

lemma mult_one_pos [Fintype A] [DecidableEq A] : ∀ (k : ℕ) (a : Fin k → A),
    1 ≤ SubsetProductTransfer.multiplicity a 1 := by
  intro k
  induction k with
  | zero => intro a; simp [mult_zero]
  | succ k ih =>
    intro a
    obtain ⟨a', s, rfl⟩ : ∃ a' s, a = Fin.snoc a' s := ⟨Fin.init a, a (Fin.last _), (Fin.snoc_init_self a).symm⟩
    exact le_trans (ih a') (mult_mono a' s 1)

lemma key_range [Fintype A] [DecidableEq A] : ∀ (k : ℕ) (a : Fin k → A) (z : A),
    ((∃ i, a i = z) → 1 ≤ SubsetProductTransfer.multiplicity a z) ∧
    ((∃ i, a i = z) → (∃ i, a i = 1) → 2 ≤ SubsetProductTransfer.multiplicity a z) := by
  intro k
  induction k with
  | zero => intro a z; simp
  | succ k ih =>
    intro a z
    obtain ⟨a', s, rfl⟩ : ∃ a' s, a = Fin.snoc a' s := ⟨Fin.init a, a (Fin.last _), (Fin.snoc_init_self a).symm⟩
    have hex : ∀ y, (∃ i, (Fin.snoc a' s : Fin (k+1) → A) i = y) ↔ (∃ i, a' i = y) ∨ s = y := by
      intro y
      rw [Fin.exists_fin_succ']
      simp
    rw [hex, hex]
    have h1 := mult_one_pos k a'
    constructor
    · rintro (h | rfl)
      · exact le_trans ((ih a' z).1 h) (mult_mono a' s z)
      · have := mult_ge a' s s 1 (one_mul s); omega
    · rintro (hz | rfl) (h1' | rfl)
      · exact le_trans ((ih a' z).2 hz h1') (mult_mono a' s z)
      · have := mult_ge a' 1 z z (mul_one z)
        have := (ih a' z).1 hz; omega
      · have := mult_ge a' s s 1 (one_mul s)
        have := (ih a' 1).2 h1' h1'
        have := mult_mono a' s s
        rcases eq_or_ne s 1 with h | h
        · subst h; omega
        · have := mult_ge a' 1 1 1 (one_mul 1)
          omega
      · have := mult_ge a' 1 1 1 (one_mul 1); omega

lemma hits_full [Fintype A] [DecidableEq A] {k : ℕ} (a : Fin k → A) (h : ∀ z, ∃ i, a i = z) :
    hits a = Fintype.card A := by
  unfold hits
  rw [Finset.filter_true_of_mem, Finset.card_univ]
  intro z _
  exact (key_range k a z).2 (h z) (h 1)

lemma c4 [Fintype A] [DecidableEq A] (k : ℕ) :
    ((univ.filter (fun a : Fin k → A => hits a < Fintype.card A)).card : ℚ) /
      (Fintype.card A)^k ≤ (Fintype.card A : ℚ)*(1-1/(Fintype.card A : ℚ))^k := by
  have hN : 1 ≤ Fintype.card A := Fintype.card_pos
  have hsub : univ.filter (fun a : Fin k → A => hits a < Fintype.card A) ⊆
      univ.biUnion (fun z : A => Fintype.piFinset (fun _ : Fin k => univ.erase z)) := by
    intro a ha
    have ha' := (Finset.mem_filter.mp ha).2
    by_contra hn
    apply (lt_irrefl _ (lt_of_eq_of_lt (hits_full a _).symm ha'))
    intro z
    by_contra hz
    apply hn
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Fintype.mem_piFinset, Finset.mem_erase, and_true]
    exact ⟨z, fun i hi => hz ⟨i, hi⟩⟩
  have hcard : (univ.filter (fun a : Fin k → A => hits a < Fintype.card A)).card ≤
      Fintype.card A * (Fintype.card A - 1)^k := by
    refine le_trans (Finset.card_le_card hsub) (le_trans Finset.card_biUnion_le ?_)
    simp [Fintype.card_piFinset, Finset.card_erase_of_mem]
  have hq : ((univ.filter (fun a : Fin k → A => hits a < Fintype.card A)).card : ℚ) ≤
      (Fintype.card A : ℚ) * ((Fintype.card A : ℚ) - 1)^k := by
    have := (Nat.cast_le (α := ℚ)).mpr hcard
    push_cast [Nat.cast_sub hN] at this
    exact this
  have hN' : (0:ℚ) < Fintype.card A := by exact_mod_cast hN
  have : (Fintype.card A : ℚ)*(1-1/(Fintype.card A : ℚ))^k =
      (Fintype.card A : ℚ) * ((Fintype.card A : ℚ) - 1)^k / (Fintype.card A)^k := by
    rw [one_sub_div hN'.ne', div_pow]; ring
  rw [this]
  exact div_le_div_of_nonneg_right hq (by positivity)

lemma pm {G : Type*} [Group G] [Fintype G] [DecidableEq G] : ∀ (k : ℕ) (u v : Fin k → Bool), u ≠ v →
    (∑ a : Fin k → G, if wordProduct a u = wordProduct a v then 1 else 0) * Fintype.card G =
      Fintype.card G ^ k := by
  intro k
  induction k with
  | zero => intro u v h; exact absurd (Subsingleton.elim u v) h
  | succ k ih =>
    intro u v huv
    obtain ⟨u', bu, rfl⟩ : ∃ u' b, u = Fin.snoc u' b := ⟨Fin.init u, u (Fin.last _), (Fin.snoc_init_self u).symm⟩
    obtain ⟨v', bv, rfl⟩ : ∃ v' b, v = Fin.snoc v' b := ⟨Fin.init v, v (Fin.last _), (Fin.snoc_init_self v).symm⟩
    rw [sum_snoc]
    simp only [wp_snoc]
    by_cases hb : bu = bv
    · subst hb
      have hne : u' ≠ v' := by rintro rfl; exact huv rfl
      have : ∀ a : Fin k → G, (∑ s : G, if (if bu then wordProduct a u' * s else wordProduct a u') =
          (if bu then wordProduct a v' * s else wordProduct a v') then 1 else 0) =
          Fintype.card G * (if wordProduct a u' = wordProduct a v' then 1 else 0) := by
        intro a
        cases bu <;> simp
      rw [Finset.sum_congr rfl (fun a _ => this a), ← Finset.mul_sum, pow_succ, ← ih u' v' hne]
      ring
    · have : ∀ a : Fin k → G, (∑ s : G, if (if bu then wordProduct a u' * s else wordProduct a u') =
          (if bv then wordProduct a v' * s else wordProduct a v') then 1 else 0) = 1 := by
        intro a
        cases bu <;> cases bv <;> simp at hb ⊢
        · rw [Finset.card_eq_one]
          refine ⟨(wordProduct a v')⁻¹ * wordProduct a u', ?_⟩
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          rw [eq_inv_mul_iff_mul_eq]
          exact eq_comm
        · rw [Finset.card_eq_one]
          refine ⟨(wordProduct a u')⁻¹ * wordProduct a v', ?_⟩
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          rw [eq_inv_mul_iff_mul_eq]
      rw [Finset.sum_congr rfl (fun a _ => this a)]
      simp [pow_succ]

section K2
variable {α : Type*} [Fintype α] [DecidableEq α]

def I (P : Prop) [Decidable P] : ℚ := if P then 1 else 0

lemma s2 (a b : α) : ∑ z : α, I (a = z) * I (b = z) = I (a = b) := by
  rw [Finset.sum_eq_single a]
  · simp only [I]; split_ifs <;> aesop
  · intro z _ hz; simp [I, Ne.symm hz]
  · simp

lemma s3 (a b c : α) : ∑ z : α, I (a = z) * I (b = z) * I (c = z) = I (a = b ∧ a = c) := by
  rw [Finset.sum_eq_single a]
  · simp only [I]; split_ifs <;> aesop
  · intro z _ hz; simp [I, Ne.symm hz]
  · simp

lemma s4 (a b c d : α) : ∑ z : α, I (a = z) * I (b = z) * I (c = z) * I (d = z) =
    I (a = b ∧ a = c ∧ a = d) := by
  rw [Finset.sum_eq_single a]
  · simp only [I]; split_ifs <;> aesop
  · intro z _ hz; simp [I, Ne.symm hz]
  · simp

def H4 (p0 p1 p2 p3 : α) : ℚ :=
  I (p0=p1) + I (p0=p2) + I (p0=p3) + I (p1=p2) + I (p1=p3) + I (p2=p3)
  - 2*(I (p0=p1∧p0=p2) + I (p0=p1∧p0=p3) + I (p0=p2∧p0=p3) + I (p1=p2∧p1=p3))
  + 3*I (p0=p1∧p0=p2∧p0=p3)

lemma card4 (p0 p1 p2 p3 : α) :
    ((univ.filter (fun z => 2 ≤ (if p0 = z then 1 else 0) + (if p1 = z then 1 else 0) +
      (if p2 = z then 1 else 0) + (if p3 = z then 1 else 0))).card : ℚ) = H4 p0 p1 p2 p3 := by
  rw [Finset.natCast_card_filter]
  have hpt : ∀ z, (if 2 ≤ (if p0 = z then 1 else 0) + (if p1 = z then 1 else 0) +
      (if p2 = z then 1 else 0) + (if p3 = z then 1 else 0) then (1:ℚ) else 0) =
      I (p0 = z) * I (p1 = z) + I (p0 = z) * I (p2 = z) + I (p0 = z) * I (p3 = z) +
      I (p1 = z) * I (p2 = z) + I (p1 = z) * I (p3 = z) + I (p2 = z) * I (p3 = z)
      - 2 * (I (p0 = z) * I (p1 = z) * I (p2 = z) + I (p0 = z) * I (p1 = z) * I (p3 = z) +
        I (p0 = z) * I (p2 = z) * I (p3 = z) + I (p1 = z) * I (p2 = z) * I (p3 = z))
      + 3 * (I (p0 = z) * I (p1 = z) * I (p2 = z) * I (p3 = z)) := by
    intro z
    by_cases h0 : p0 = z <;> by_cases h1 : p1 = z <;> by_cases h2 : p2 = z <;> by_cases h3 : p3 = z <;>
      simp [I, h0, h1, h2, h3] <;> norm_num
  rw [Finset.sum_congr rfl (fun z _ => hpt z)]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, s2, s3, s4, H4]

omit [Fintype α] in
lemma H4_sq (p0 p1 p2 p3 : α) : H4 p0 p1 p2 p3 ^ 2 = H4 p0 p1 p2 p3 +
    2 * (I (p0=p1 ∧ p2=p3 ∧ p0≠p2) + I (p0=p2 ∧ p1=p3 ∧ p0≠p1) + I (p0=p3 ∧ p1=p2 ∧ p0≠p1)) := by
  unfold H4
  by_cases h01 : p0 = p1 <;> by_cases h02 : p0 = p2 <;> by_cases h03 : p0 = p3 <;>
    by_cases h12 : p1 = p2 <;> by_cases h13 : p1 = p3 <;> by_cases h23 : p2 = p3 <;>
    simp_all [I] <;> norm_num

end K2

def pair {R : Type*} (X Y : R) : Fin 2 → R :=
  Fin.snoc (Fin.snoc (Fin.elim0 : Fin 0 → R) X : Fin 1 → R) Y

lemma sum_pair2 {R M : Type*} [Fintype R] [AddCommMonoid M] (f : (Fin 2 → R) → M) :
    ∑ a, f a = ∑ X, ∑ Y, f (pair X Y) := by
  rw [sum_snoc, sum_snoc, Fintype.sum_unique, Subsingleton.elim (default : Fin 0 → R) Fin.elim0]
  rfl

lemma mult_pair [DecidableEq A] (X Y z : A) :
    SubsetProductTransfer.multiplicity (pair X Y) z =
      (if 1 = z then 1 else 0) + (if X = z then 1 else 0) + (if Y = z then 1 else 0) +
        (if X * Y = z then 1 else 0) := by
  unfold SubsetProductTransfer.multiplicity
  rw [sum_pair2]
  simp only [pair, wp_snoc, Fintype.sum_bool, if_true, Bool.false_eq_true, if_false]
  have h0 : wordProduct (Fin.elim0 : Fin 0 → A) (Fin.elim0 : Fin 0 → Bool) = 1 := rfl
  rw [h0]
  simp only [one_mul]
  omega

lemma hits_pair [Fintype A] [DecidableEq A] (X Y : A) :
    (hits (pair X Y) : ℚ) = H4 1 X Y (X*Y) := by
  unfold hits
  simp_rw [mult_pair]
  exact card4 _ _ _ _

section RingSums
variable {R : Type*} [Ring R] [Fintype R] [DecidableEq R]

omit [Fintype R] in
lemma H4_pt (X Y : R) : H4 1 X Y (X*Y) = I (1=X) + I (1=Y) + I (X*Y=1) + I (X=Y) + I (X = X*Y) + I (Y = X*Y)
    - 3 * I (1=X ∧ 1=Y) - 2 * I (X=Y ∧ X*X=X) := by
  unfold H4
  have e1 : I (1=X ∧ 1=X*Y) = I (1=X ∧ 1=Y) := by
    by_cases h : 1 = X
    · subst h; simp
    · simp [I, h]
  have e2 : I (1=Y ∧ 1=X*Y) = I (1=X ∧ 1=Y) := by
    by_cases h : 1 = Y
    · subst h; simp [I, eq_comm]
    · simp [I, h]
  have e3 : I (1=X ∧ 1=Y ∧ 1=X*Y) = I (1=X ∧ 1=Y) := by
    by_cases h : 1 = X
    · subst h; simp
    · simp [I, h]
  have e4 : I (X=Y ∧ X=X*Y) = I (X=Y ∧ X*X=X) := by
    by_cases h : X = Y
    · subst h; simp [I, eq_comm]
    · simp [I, h]
  have e5 : I (1 = X*Y) = I (X*Y=1) := by simp [I, eq_comm]
  rw [e1, e2, e3, e4, e5]
  ring

omit [Fintype R] in
lemma H4_extra (X Y : R) : I (1=X ∧ Y=X*Y ∧ 1≠Y) + I (1=Y ∧ X=X*Y ∧ 1≠X) + I (1=X*Y ∧ X=Y ∧ 1≠X) =
    I (1=X) + I (1=Y) + I (X=Y ∧ X*X=1) - 3 * I (1=X ∧ 1=Y) := by
  by_cases hX : 1 = X
  · subst hX
    by_cases hY : 1 = Y
    · subst hY; simp [I]; norm_num
    · simp [I, hY]
  · by_cases hY : 1 = Y
    · subst hY; simp [I, hX, Ne.symm hX]
    · by_cases hXY : X = Y
      · subst hXY; simp [I, hX, eq_comm]
      · simp [I, hX, hY, hXY]

lemma sumI_X : ∑ X : R, ∑ _Y : R, I (1 = X) = Fintype.card R := by
  simp [I]

lemma sumI_Y : ∑ _X : R, ∑ Y : R, I (1 = Y) = Fintype.card R := by
  simp [I]

omit [Ring R] in
lemma sumI_XY : ∑ X : R, ∑ Y : R, I (X = Y) = Fintype.card R := by
  simp [I]

lemma sumI_11 : ∑ X : R, ∑ Y : R, I (1 = X ∧ 1 = Y) = 1 := by
  simp [I, ite_and]

lemma sumI_D : ∑ X : R, ∑ Y : R, I (X = Y ∧ X*X = X) = ∑ X : R, I (X*X = X) := by
  simp [I, ite_and]

lemma sumI_J : ∑ X : R, ∑ Y : R, I (X = Y ∧ X*X = 1) = ∑ X : R, I (X*X = 1) := by
  simp [I, ite_and]

lemma sumI_T1 : ∑ X : R, ∑ Y : R, I (X = X*Y) = ∑ X : R, ∑ Y : R, I (X*Y = 0) := by
  apply Finset.sum_congr rfl; intro X _
  rw [← (Equiv.subRight (1:R)).sum_comp (fun Y => I (X*Y = 0))]
  apply Finset.sum_congr rfl; intro Y _
  simp only [Equiv.subRight_apply, I, mul_sub, mul_one, sub_eq_zero]
  exact if_congr eq_comm rfl rfl

lemma sumI_T2 : ∑ X : R, ∑ Y : R, I (Y = X*Y) = ∑ X : R, ∑ Y : R, I (X*Y = 0) := by
  rw [← (Equiv.subRight (1:R)).sum_comp (fun X => ∑ Y : R, I (X*Y = 0))]
  apply Finset.sum_congr rfl; intro X _
  apply Finset.sum_congr rfl; intro Y _
  simp only [Equiv.subRight_apply, I, sub_mul, one_mul, sub_eq_zero]
  exact if_congr eq_comm rfl rfl

lemma natCard_eq_sumI {β : Type*} [Fintype β] (P : β → Prop) [DecidablePred P] :
    (Nat.card {x // P x} : ℚ) = ∑ x, I (P x) := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.natCast_card_filter]
  rfl

end RingSums

section Rank
open Module MatrixCollisionCounts
variable {F : Type*} [Field F] [Fintype F]

lemma sum_cons {α M : Type*} [Fintype α] [AddCommMonoid M] {k : ℕ} (f : (Fin (k+1) → α) → M) :
    ∑ a, f a = ∑ s : α, ∑ a' : Fin k → α, f (Fin.cons s a') := by
  rw [← (Fin.consEquiv (fun _ => α)).sum_comp, Fintype.sum_prod_type]
  rfl

lemma rr (n : ℕ) (wgt : ℕ → ℕ) : ∀ (t : ℕ) (W : Submodule F (Fin n → F)),
    ∑ rows : Fin t → (Fin n → F),
      wgt (finrank F (W ⊔ Submodule.span F (Set.range rows) : Submodule F (Fin n → F))) =
      rankRec (Fintype.card F) n wgt t (finrank F W) := by
  intro t
  induction t with
  | zero =>
    intro W
    rw [Fintype.sum_unique, Set.range_eq_empty, Submodule.span_empty, sup_bot_eq]
    rfl
  | succ t ih =>
    intro W
    classical
    rw [sum_cons]
    have hstep : ∀ v : Fin n → F, ∑ a' : Fin t → (Fin n → F),
        wgt (finrank F (W ⊔ Submodule.span F (Set.range (Fin.cons v a' : Fin (t+1) → Fin n → F)) :
          Submodule F (Fin n → F))) =
        if v ∈ W then rankRec (Fintype.card F) n wgt t (finrank F W)
        else rankRec (Fintype.card F) n wgt t (finrank F W + 1) := by
      intro v
      have : ∀ a' : Fin t → (Fin n → F),
          (W ⊔ Submodule.span F (Set.range (Fin.cons v a' : Fin (t+1) → Fin n → F)) : Submodule F (Fin n → F)) =
          (W ⊔ Submodule.span F {v}) ⊔ Submodule.span F (Set.range a') := by
        intro a'
        have hr : Set.range (Fin.cons v a' : Fin (t+1) → Fin n → F) = insert v (Set.range a') :=
          Fin.range_cons v a'
        rw [hr, Submodule.span_insert, sup_assoc]
      rw [Finset.sum_congr rfl (fun a' _ => by rw [this a']), ih]
      split_ifs with hv
      · rw [sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem _ _).mpr hv)]
      · rw [Submodule.finrank_sup_span_singleton hv]
    simp_rw [hstep]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
    have hc : (univ.filter (fun v : Fin n → F => v ∈ W)).card = Fintype.card F ^ finrank F W := by
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
        Module.natCard_eq_pow_finrank (K := F) (V := W), Nat.card_eq_fintype_card]
    have htot := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin n → F)))
      (fun v => v ∈ W)
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at htot
    have hc2 : (univ.filter (fun v : Fin n → F => ¬ v ∈ W)).card =
        Fintype.card F ^ n - Fintype.card F ^ finrank F W := by omega
    rw [hc, hc2]
    simp only [rankRec]

lemma card_ker {n : ℕ} (X : Matrix (Fin n) (Fin n) F) :
    Nat.card {Y : Matrix (Fin n) (Fin n) F // X * Y = 0} = Fintype.card F ^ (n * (n - X.rank)) := by
  let e : {Y : Matrix (Fin n) (Fin n) F // X * Y = 0} ≃ (Fin n → LinearMap.ker X.mulVecLin) :=
    { toFun := fun Y j => ⟨fun i => Y.1 i j, by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
        funext i
        have := congrFun (congrFun Y.2 i) j
        simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this⟩
      invFun := fun f => ⟨Matrix.of (fun i j => (f j).1 i), by
        ext i j
        have := congrFun (LinearMap.mem_ker.mp (f j).2) i
        rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply] at this
        rw [Matrix.mul_apply, Matrix.zero_apply]
        exact this⟩
      left_inv := fun Y => rfl
      right_inv := fun f => rfl }
  rw [Nat.card_congr e, Nat.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Module.natCard_eq_pow_finrank (K := F) (V := LinearMap.ker X.mulVecLin),
    Nat.card_eq_fintype_card (α := F), ← pow_mul]
  have hrn := LinearMap.finrank_range_add_finrank_ker X.mulVecLin
  rw [Module.finrank_fin_fun] at hrn
  have hr : X.rank = finrank F (LinearMap.range X.mulVecLin) := rfl
  congr 1
  rw [hr]
  rw [mul_comm]
  congr 1
  omega

lemma T_formula (n : ℕ) : T F n = rankRec (Fintype.card F) n (fun r => Fintype.card F^(n*(n-r))) n 0 := by
  unfold T ZeroPairs
  rw [Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype (fun X Y : Mat F n => X*Y=0)), Nat.card_sigma]
  simp_rw [card_ker]
  have h := rr (F := F) n (fun r => Fintype.card F^(n*(n-r))) n ⊥
  rw [finrank_bot] at h
  rw [← h]
  apply Finset.sum_congr rfl
  intro X _
  rw [Matrix.rank_eq_finrank_span_row, bot_sup_eq]
  rfl

end Rank

section Assemble
open MatrixCollisionCounts
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

lemma hG (n : ℕ) : ∑ X : Mat F n, ∑ Y : Mat F n, I (X*Y = 1) = (G F n : ℚ) := by
  unfold G
  let e : (Mat F n)ˣ ≃ {p : Mat F n × Mat F n // p.1 * p.2 = 1} :=
    { toFun := fun u => ⟨(u.val, u.inv), u.val_inv⟩
      invFun := fun p => ⟨p.1.1, p.1.2, p.2, (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp p.2⟩
      left_inv := fun u => rfl
      right_inv := fun p => rfl }
  rw [Nat.card_congr e, natCard_eq_sumI, Fintype.sum_prod_type]

lemma hT (n : ℕ) : ∑ X : Mat F n, ∑ Y : Mat F n, I (X*Y = 0) = (T F n : ℚ) := by
  unfold T ZeroPairs
  rw [natCard_eq_sumI, Fintype.sum_prod_type]

lemma hD (n : ℕ) : ∑ X : Mat F n, I (X*X = X) = (D F n : ℚ) := by
  unfold D Idempotents
  rw [natCard_eq_sumI]

lemma hJ (n : ℕ) : ∑ X : Mat F n, I (X*X = 1) = (J F n : ℚ) := by
  unfold J Involutions
  rw [natCard_eq_sumI]

lemma hS1 (n : ℕ) : ∑ X : Mat F n, ∑ Y : Mat F n, H4 1 X Y (X*Y) =
    3 * (Fintype.card (Mat F n) : ℚ) + G F n + 2 * T F n - 2 * D F n - 3 := by
  simp only [H4_pt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [sumI_X, sumI_Y, sumI_XY, sumI_11, sumI_D, sumI_T1, sumI_T2, hG, hT, hD]
  ring

lemma hS2 (n : ℕ) : ∑ X : Mat F n, ∑ Y : Mat F n, (H4 1 X Y (X*Y))^2 =
    7 * (Fintype.card (Mat F n) : ℚ) + G F n + 2 * J F n + 2 * T F n - 2 * D F n - 9 := by
  simp only [H4_sq, H4_extra, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hS1, sumI_X, sumI_Y, sumI_11, sumI_J, hJ]
  ring

lemma hGL (n : ℕ) : G F n = (∏ j : Fin n, (Fintype.card F ^ n - Fintype.card F ^ j.val)) := by
  unfold G
  have := Matrix.card_GL_field (𝔽 := F) (n := n)
  exact this
end Assemble

end OMAProof

open Finset OMA.S_mo_420885 SubsetProductTransfer MatrixCollisionCounts OMAProof in
theorem OMA.solution : type_of% @OMA.S_mo_420885.main := by
  intro F _ _ _ n k A
  have h2 : (∑ a : Fin k → A, (hits a : ℚ)) / (Fintype.card A)^k = transferMean A k := by
    unfold transferMean
    congr 1
    simp_rw [hits_eq]
    exact sum_profile k (fun c => (stateHits c : ℚ))
  have hM : (Fintype.card A : ℚ) = (Fintype.card F : ℚ)^(n*n) := by
    simp [A, Matrix, pow_mul]
  refine ⟨?_, h2, ?_, c4 k, ?_, T_formula n, ?_, ?_⟩
  · intro j
    congr 1
    rw [Finset.natCast_card_filter]
    simp_rw [hits_eq]
    rw [sum_profile k (fun c => if stateHits c = j then (1:ℚ) else 0), Finset.sum_filter]
    simp [mul_ite]
  · intro μ
    have hμ : μ = transferMean A k := h2
    rw [hμ]
    congr 1
    simp_rw [hits_eq]
    exact sum_profile k (fun c => ((stateHits c : ℚ) - transferMean A k)^2)
  · intro M μ
    have hM0 : M ≠ 0 := by positivity
    have hsum : ∑ a : Fin 2 → A, (hits a : ℚ) = 3*M+G F n+2*T F n-2*D F n-3 := by
      rw [sum_pair2]
      simp_rw [hits_pair]
      rw [hS1, hM]
    have hsq : ∑ a : Fin 2 → A, ((hits a : ℚ) - μ)^2 =
        (7*M+G F n+2*J F n+2*T F n-2*D F n-9) - 2*μ*(3*M+G F n+2*T F n-2*D F n-3) + M^2*μ^2 := by
      rw [sum_pair2]
      simp_rw [hits_pair]
      have : ∀ X Y : A, (H4 1 X Y (X*Y) - μ)^2 = H4 1 X Y (X*Y)^2 - 2*μ*H4 1 X Y (X*Y) + μ^2 := by
        intro X Y; ring
      simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]
      rw [hS1, hS2, hM]
      ring
    have hμ : μ = (3*M+G F n+2*T F n-2*D F n-3)/M^2 := rfl
    refine ⟨by rw [hsum], ?_⟩
    rw [hsq, hμ]
    field_simp
    ring
  · exact hGL n
  · intro u v huv
    unfold SubsetGroup.pairMatches
    exact pm k u v huv
