import OMAStatements.S_mo_385298
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_385298.Pf

open OMA.S_mo_385298

section Build
variable {F : Type} (K : OrderedField F)

lemma K_add_zero (a : F) : K.add a K.zero = a := by rw [K.add_comm]; exact K.zero_add a

lemma K_mul_one (a : F) : K.mul a K.one = a := by rw [K.mul_comm]; exact K.one_mul a

lemma K_right_distrib (a b c : F) : K.mul (K.add a b) c = K.add (K.mul a c) (K.mul b c) := by
  rw [K.mul_comm, K.left_distrib, K.mul_comm c a, K.mul_comm c b]

lemma K_add_left_cancel {a b c : F} (h : K.add a b = K.add a c) : b = c := by
  have h2 := congrArg (K.add (K.neg a)) h
  rw [← K.add_assoc, ← K.add_assoc, K.add_comm (K.neg a) a, K.add_neg, K.zero_add,
    K.zero_add] at h2
  exact h2

lemma K_mul_zero (a : F) : K.mul a K.zero = K.zero := by
  have h : K.add (K.mul a K.zero) (K.mul a K.zero) = K.add (K.mul a K.zero) K.zero := by
    rw [← K.left_distrib, K.zero_add, K_add_zero]
  exact K_add_left_cancel K h

lemma K_zero_mul (a : F) : K.mul K.zero a = K.zero := by rw [K.mul_comm]; exact K_mul_zero K a

lemma K_zero_ne_one : K.zero ≠ K.one := by
  intro h
  have := K.zero_lt_one
  rw [h] at this
  exact K.lt_irrefl _ this

noncomputable def ringOf {F : Type} (K : OrderedField F) : CommRing F :=
  letI : Zero F := ⟨K.zero⟩
  letI : Add F := ⟨K.add⟩
  letI : Neg F := ⟨K.neg⟩
  {
    add := K.add
    zero := K.zero
    neg := K.neg
    mul := K.mul
    one := K.one
    add_assoc := K.add_assoc
    zero_add := K.zero_add
    add_zero := K_add_zero K
    add_comm := K.add_comm
    neg_add_cancel := fun a => by
      change K.add (K.neg a) a = K.zero
      rw [K.add_comm]; exact K.add_neg a
    mul_assoc := K.mul_assoc
    one_mul := K.one_mul
    mul_one := K_mul_one K
    mul_comm := K.mul_comm
    left_distrib := K.left_distrib
    right_distrib := K_right_distrib K
    zero_mul := K_zero_mul K
    mul_zero := K_mul_zero K
    nsmul := nsmulRec
    zsmul := zsmulRec
    nsmul_zero := fun _ => rfl
    nsmul_succ := fun _ _ => rfl
    zsmul_zero' := fun _ => rfl
    zsmul_succ' := fun _ _ => rfl
    zsmul_neg' := fun _ _ => rfl }

noncomputable def fieldOf {F : Type} (K : OrderedField F) : Field F :=
  letI := ringOf K
  { ringOf K with
    inv := fun a => @ite _ (a = K.zero) (Classical.propDecidable _) K.zero (K.inv a)
    exists_pair_ne := ⟨K.zero, K.one, K_zero_ne_one K⟩
    mul_inv_cancel := fun a ha => by
      change K.mul a (@ite _ (a = K.zero) (Classical.propDecidable _) K.zero (K.inv a)) = K.one
      rw [if_neg (show ¬ a = K.zero from ha)]
      exact K.mul_inv ha
    inv_zero := by
      change (@ite _ (K.zero = K.zero) (Classical.propDecidable _) K.zero (K.inv K.zero)) = K.zero
      rw [if_pos rfl]
    nnqsmul := _
    qsmul := _ }

noncomputable def orderOf {F : Type} (K : OrderedField F) : LinearOrder F where
  le := fle K
  lt := K.lt
  le_refl := fun a => Or.inr rfl
  le_trans := fun a b c hab hbc => by
    rcases hab with h1 | rfl
    · rcases hbc with h2 | rfl
      · exact Or.inl (K.lt_trans h1 h2)
      · exact Or.inl h1
    · exact hbc
  le_antisymm := fun a b hab hba => by
    rcases hab with h1 | h1
    · rcases hba with h2 | h2
      · exact absurd (K.lt_trans h1 h2) (K.lt_irrefl a)
      · exact h2.symm
    · exact h1
  lt_iff_le_not_ge := fun a b => by
    constructor
    · intro h
      refine ⟨Or.inl h, ?_⟩
      rintro (h2 | h2)
      · exact K.lt_irrefl a (K.lt_trans h h2)
      · subst h2; exact K.lt_irrefl _ h
    · rintro ⟨h1 | h1, h2⟩
      · exact h1
      · exact absurd (Or.inr h1.symm) h2
  le_total := fun a b => by
    rcases K.le_total a b with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inl h)
  toDecidableLE := Classical.decRel _


lemma strictOf {F : Type} (K : OrderedField F) :
    letI := fieldOf K
    letI := orderOf K
    IsStrictOrderedRing F := by
  letI := fieldOf K
  letI := orderOf K
  haveI : IsOrderedAddMonoid F := {
    add_le_add_left := fun a b h c => by
      change fle K (K.add a c) (K.add b c)
      rcases h with h | h
      · left
        rw [K.add_comm a c, K.add_comm b c]
        exact K.lt_add_left c h
      · right; rw [h] }
  haveI : ZeroLEOneClass F := ⟨Or.inl K.zero_lt_one⟩
  exact IsStrictOrderedRing.of_mul_pos fun a b ha hb => by
    change K.lt K.zero (K.mul a b)
    have := K.lt_mul_pos (c := a) ha hb
    change K.lt (K.mul a K.zero) _ at this
    rwa [K_mul_zero] at this

end Build

structure Compat {L : Type} [Field L] [LinearOrder L] (K : OrderedField L) : Prop where
  zero : K.zero = 0
  one : K.one = 1
  add : ∀ a b, K.add a b = a + b
  mul : ∀ a b, K.mul a b = a * b
  neg : ∀ a, K.neg a = -a
  inv : ∀ a, a ≠ 0 → K.inv a = a⁻¹
  lt : ∀ a b, K.lt a b ↔ a < b

lemma compatOf {F : Type} (K : OrderedField F) :
    letI := fieldOf K
    letI := orderOf K
    Compat K := by
  letI := fieldOf K
  letI := orderOf K
  refine ⟨rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, ?_, fun _ _ => Iff.rfl⟩
  intro a ha
  change K.inv a = @ite _ (a = K.zero) (Classical.propDecidable _) K.zero (K.inv a)
  rw [if_neg (show ¬ a = K.zero from ha)]

section Gen
variable {L : Type} [Field L] [LinearOrder L] [IsStrictOrderedRing L]
  {K : OrderedField L} (hK : Compat K)
include hK

lemma fsum_eq {r : Nat} (f : Fin r → L) : fsum K f = ∑ i, f i := by
  induction r with
  | zero => simp [fsum, hK.zero]
  | succ n ih => rw [fsum, hK.add, ih, Fin.sum_univ_castSucc]

lemma fdot_eq {n : Nat} (u v : Fin n → L) : fdot K u v = ∑ j, u j * v j := by
  unfold fdot; rw [fsum_eq hK]; simp [hK.mul]

lemma fdiv_eq {a b : L} (hb : b ≠ 0) : fdiv K a b = a / b := by
  unfold fdiv; rw [hK.mul, hK.inv _ hb, div_eq_mul_inv]

lemma fsub_eq (a b : L) : fsub K a b = a - b := by
  unfold fsub; rw [hK.add, hK.neg, sub_eq_add_neg]

lemma fle_iff (a b : L) : fle K a b ↔ a ≤ b := by
  unfold fle; rw [hK.lt, le_iff_lt_or_eq]

lemma fpow_eq (a : L) (p : Nat) : fpow K a p = a ^ p := by
  induction p with
  | zero => simp [fpow, hK.one]
  | succ n ih => rw [fpow, hK.mul, ih, pow_succ]

lemma fscale_eq (p : Nat) (a : L) : fscale K p a = (p : L) * a := by
  induction p with
  | zero => simp [fscale, hK.zero]
  | succ n ih => rw [fscale, hK.add, ih]; push_cast; ring

lemma algMoment_eq {r n : Nat} (A : Fin r → Fin n → L) (w : Fin r → L) (hT : ∑ i, w i ≠ 0)
    (j : Fin n) : algMoment K A w j = (∑ i, w i * A i j) / ∑ i, w i := by
  unfold algMoment
  rw [fsum_eq hK, fdiv_eq hK (by rwa [fsum_eq hK]), fsum_eq hK]
  simp [hK.mul]

lemma dot_alg {r n : Nat} (A : Fin r → Fin n → L) (w : Fin r → L) (hT : ∑ i, w i ≠ 0)
    (c : Fin n → L) :
    ∑ j, c j * algMoment K A w j = (∑ i, w i * ∑ j, c j * A i j) / ∑ i, w i := by
  simp only [algMoment_eq hK A w hT]
  rw [eq_div_iff hT, Finset.sum_mul]
  have : ∀ j, c j * ((∑ i, w i * A i j) / ∑ i, w i) * ∑ i, w i = ∑ i, c j * (w i * A i j) := by
    intro j; rw [← Finset.mul_sum]; field_simp
  simp only [this]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

lemma scale_inv {r n : Nat} (A : Fin r → Fin n → L) (w : Fin r → L) (lam : L) (hl : lam ≠ 0)
    (hT : ∑ i, w i ≠ 0) : algMoment K A (fun i => lam * w i) = algMoment K A w := by
  have hT2 : ∑ i, lam * w i ≠ 0 := by rw [← Finset.mul_sum]; exact mul_ne_zero hl hT
  funext j
  rw [algMoment_eq hK A _ hT2, algMoment_eq hK A _ hT, ← Finset.mul_sum]
  simp only [mul_assoc]
  rw [← Finset.mul_sum, mul_div_mul_left _ _ hl]

lemma exp_add' (E : ExpData K) (a b : L) : E.exp (a + b) = E.exp a * E.exp b := by
  have := E.exp_add a b; rwa [hK.add, hK.mul] at this

lemma exp_pos' (E : ExpData K) (a : L) : 0 < E.exp a := by
  have := E.exp_pos a; rwa [hK.lt, hK.zero] at this

lemma exp_zero' (E : ExpData K) : E.exp 0 = 1 := by
  have h := exp_add' hK E 0 0
  rw [add_zero] at h
  have hp := (exp_pos' hK E 0).ne'
  have : E.exp 0 * E.exp 0 = E.exp 0 * 1 := by rw [← h, mul_one]
  exact mul_left_cancel₀ hp this

lemma exp_nsmul' (E : ExpData K) (p : Nat) (x : L) : E.exp ((p : L) * x) = E.exp x ^ p := by
  induction p with
  | zero => simp [exp_zero' hK E]
  | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, exp_add' hK E, ih, pow_succ]

lemma exp_mono' (E : ExpData K) {a b : L} (h : a < b) : E.exp a < E.exp b := by
  have := E.exp_strictMono ((hK.lt a b).2 h); rwa [hK.lt] at this


lemma gpart1 (r n : Nat) (A : Fin r → Fin n → L) :
      (∀ (w : Fin r → L) (s : Fin r → Bool),
        sympMoment K A (fun i => if s i then K.neg (w i) else w i) = sympMoment K A w) ∧
      (∀ (E : ExpData K) (p : Nat) (α : Fin n → L),
        powMoment K A p (torusWeights K E A α) =
          algMoment K A (torusWeights K E A (fun j => fscale K p (α j)))) ∧
      (∀ (E : ExpData K) (α : Fin n → L),
        sympMoment K A (torusWeights K E A α) =
          algMoment K A (torusWeights K E A (fun j => K.add (α j) (α j)))) ∧
      (∀ (w : Fin r → L) (lam : L), lam ≠ K.zero → fsum K w ≠ K.zero →
        algMoment K A (fun i => K.mul lam (w i)) = algMoment K A w) ∧
      (∀ (w : Fin r → L) (lam : L), lam ≠ K.zero →
        fsum K (fun i => K.mul (w i) (w i)) ≠ K.zero →
        sympMoment K A (fun i => K.mul lam (w i)) = sympMoment K A w) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro w s
    unfold sympMoment
    congr 1
    funext i
    dsimp only
    split_ifs <;> simp [hK.mul, hK.neg]
  · intro E p α
    unfold powMoment torusWeights
    congr 1
    funext i
    rw [fpow_eq hK, fdot_eq hK, fdot_eq hK]
    simp only [fscale_eq hK]
    rw [← exp_nsmul' hK E, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  · intro E α
    unfold sympMoment torusWeights
    congr 1
    funext i
    rw [fdot_eq hK, fdot_eq hK, hK.mul, ← exp_add' hK E, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hK.add]; ring
  · intro w lam hl hT
    rw [hK.zero] at hl
    rw [fsum_eq hK, hK.zero] at hT
    simp only [hK.mul]
    exact scale_inv hK A w lam hl hT
  · intro w lam hl hT
    rw [hK.zero] at hl
    rw [fsum_eq hK, hK.zero] at hT
    simp only [hK.mul] at hT
    unfold sympMoment
    have : (fun i => K.mul (K.mul lam (w i)) (K.mul lam (w i))) =
        fun i => (lam * lam) * K.mul (w i) (w i) := by
      funext i; simp only [hK.mul]; ring
    rw [this]
    simp only [hK.mul]
    exact scale_inv hK A _ _ (mul_ne_zero hl hl) hT

lemma gpart2 (r n : Nat) (A : Fin r → Fin n → L)
      (w : Fin r → L) (c : Fin n → L) (m M : L) :
      (∀ i, fle K K.zero (w i)) →
      K.lt K.zero (fsum K w) →
      (∀ i, fle K m (fdot K c (A i))) →
      (∀ i, fle K (fdot K c (A i)) M) →
      fle K m (fdot K c (algMoment K A w)) ∧
      fle K (fdot K c (algMoment K A w)) M ∧
      (fdot K c (algMoment K A w) = M ↔
        ∀ i, K.lt (fdot K c (A i)) M → w i = K.zero) := by
  intro hw hT hm hM
  simp only [fle_iff hK, hK.zero, hK.lt, fdot_eq hK, fsum_eq hK] at *
  have hT' : ∑ i, w i ≠ 0 := hT.ne'
  rw [dot_alg hK A w hT' c]
  set v : Fin r → L := fun i => ∑ j, c j * A i j with hv
  have hm' : ∀ i, m ≤ v i := hm
  have hM' : ∀ i, v i ≤ M := hM
  have e1 : m * ∑ i, w i ≤ ∑ i, w i * v i := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hm' i) (hw i)
  have e2 : ∑ i, w i * v i ≤ M * ∑ i, w i := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by rw [mul_comm M]; exact mul_le_mul_of_nonneg_left (hM' i) (hw i)
  refine ⟨(le_div_iff₀ hT).2 e1, (div_le_iff₀ hT).2 e2, ?_⟩
  rw [div_eq_iff hT']
  have key : M * ∑ i, w i - ∑ i, w i * v i = ∑ i, w i * (M - v i) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hnn : ∀ i ∈ Finset.univ, 0 ≤ w i * (M - v i) :=
    fun i _ => mul_nonneg (hw i) (sub_nonneg.2 (hM' i))
  constructor
  · intro h i hi
    have h0 : ∑ i, w i * (M - v i) = 0 := by rw [← key, h]; ring
    have := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 h0 i (Finset.mem_univ _)
    rcases mul_eq_zero.1 this with h1 | h1
    · exact h1
    · exact absurd (sub_eq_zero.1 h1) (ne_of_gt hi)
  · intro h
    have h0 : ∑ i, w i * (M - v i) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rcases lt_or_eq_of_le (hM' i) with h1 | h1
      · rw [h i h1, zero_mul]
      · rw [h1, sub_self, mul_zero]
    have : M * ∑ i, w i - ∑ i, w i * v i = 0 := by rw [key, h0]
    linarith


lemma cheb {r : Nat} (a e u : Fin r → L) :
    2 * ((∑ i, a i * e i * u i) * (∑ i, a i) - (∑ i, a i * u i) * (∑ i, a i * e i)) =
      ∑ i, ∑ j, a i * a j * ((e i - e j) * (u i - u j)) := by
  have h1 : (∑ i, a i * e i * u i) * (∑ i, a i) - (∑ i, a i * u i) * (∑ i, a i * e i) =
      ∑ i, ∑ j, (a i * e i * u i * a j - a i * u i * (a j * e j)) := by
    rw [Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [Finset.sum_sub_distrib]
  have h2 : ∑ i, ∑ j, (a i * e i * u i * a j - a i * u i * (a j * e j)) =
      ∑ i, ∑ j, (a j * e j * u j * a i - a j * u j * (a i * e i)) := Finset.sum_comm
  rw [h1, two_mul]
  nth_rewrite 2 [h2]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

lemma cheb_term (E : ExpData K) (x y : L) :
    0 ≤ (E.exp x - E.exp y) * (x - y) := by
  rcases lt_trichotomy x y with h | h | h
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (exp_mono' hK E h).le) (sub_nonpos.2 h.le)
  · rw [h]; simp
  · exact mul_nonneg (sub_nonneg.2 (exp_mono' hK E h).le) (sub_nonneg.2 h.le)

lemma gpart3 (E : ExpData K) (r n : Nat)
      (A : Fin r → Fin n → L) (α β : Fin n → L) :
      0 < r →
      fle K K.zero
        (fdot K (fun j => fsub K (β j) (α j))
          (fun j => fsub K
            (algMoment K A (torusWeights K E A β) j)
            (algMoment K A (torusWeights K E A α) j))) ∧
      (algMoment K A (torusWeights K E A β) = algMoment K A (torusWeights K E A α) ↔
        ∀ i k : Fin r,
          fdot K (fun j => fsub K (β j) (α j)) (A i) =
            fdot K (fun j => fsub K (β j) (α j)) (A k)) := by
  intro hr
  set a : Fin r → L := fun i => E.exp (∑ j, α j * A i j) with ha
  set u : Fin r → L := fun i => ∑ j, (β j - α j) * A i j with hu
  set e : Fin r → L := fun i => E.exp (u i) with he
  have hwa : torusWeights K E A α = a := by
    funext i; simp only [torusWeights, fdot_eq hK, ha]
  have hwb : torusWeights K E A β = fun i => a i * e i := by
    funext i
    simp only [torusWeights, fdot_eq hK, ha, he, hu]
    rw [← exp_add' hK E, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hapos : ∀ i, 0 < a i := fun i => exp_pos' hK E _
  have hepos : ∀ i, 0 < e i := fun i => exp_pos' hK E _
  have hne : (Finset.univ : Finset (Fin r)).Nonempty := ⟨⟨0, hr⟩, Finset.mem_univ _⟩
  have hTa : 0 < ∑ i, a i := Finset.sum_pos (fun i _ => hapos i) hne
  have hTb : 0 < ∑ i, a i * e i := Finset.sum_pos (fun i _ => mul_pos (hapos i) (hepos i)) hne
  have hdot : ∀ (μ ν : Fin n → L), fdot K (fun j => fsub K (β j) (α j))
      (fun j => fsub K (μ j) (ν j)) =
      ∑ j, (β j - α j) * μ j - ∑ j, (β j - α j) * ν j := by
    intro μ ν
    rw [fdot_eq hK, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [fsub_eq hK, fsub_eq hK]; ring
  have hb' := dot_alg hK A (fun i => a i * e i) hTb.ne' (fun j => β j - α j)
  have ha' := dot_alg hK A a hTa.ne' (fun j => β j - α j)
  have hkey : ∑ j, (β j - α j) * algMoment K A (fun i => a i * e i) j -
      ∑ j, (β j - α j) * algMoment K A a j =
      ((∑ i, a i * e i * u i) * (∑ i, a i) - (∑ i, a i * u i) * (∑ i, a i * e i)) /
        ((∑ i, a i * e i) * ∑ i, a i) := by
    rw [hb', ha']
    rw [div_sub_div _ _ hTb.ne' hTa.ne']
    congr 1
    simp only [hu]
    ring
  have hD : ∀ i j, 0 ≤ a i * a j * ((e i - e j) * (u i - u j)) :=
    fun i j => mul_nonneg (mul_pos (hapos i) (hapos j)).le (cheb_term hK E _ _)
  have hnum : 0 ≤ (∑ i, a i * e i * u i) * (∑ i, a i) - (∑ i, a i * u i) * (∑ i, a i * e i) := by
    have := cheb hK a e u
    have h2 : 0 ≤ ∑ i, ∑ j, a i * a j * ((e i - e j) * (u i - u j)) :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hD i j
    linarith
  have hu_eq : ∀ i, fdot K (fun j => fsub K (β j) (α j)) (A i) = u i := by
    intro i; rw [fdot_eq hK]; simp only [fsub_eq hK, hu]
  refine ⟨?_, ?_⟩
  · rw [fle_iff hK, hK.zero, hdot, hwa, hwb, hkey]
    exact div_nonneg hnum (mul_pos hTb hTa).le
  · simp only [hu_eq]
    rw [hwa, hwb]
    constructor
    · intro h
      have h0 : ((∑ i, a i * e i * u i) * (∑ i, a i) - (∑ i, a i * u i) * (∑ i, a i * e i)) /
          ((∑ i, a i * e i) * ∑ i, a i) = 0 := by rw [← hkey, h, sub_self]
      rw [div_eq_zero_iff] at h0
      rcases h0 with h0 | h0
      · have hs := cheb hK a e u
        rw [h0, mul_zero] at hs
        intro i k
        have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
          Finset.sum_nonneg fun j _ => hD i j)).1 hs.symm i (Finset.mem_univ _)
        have hz2 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hD i j)).1 hz k
          (Finset.mem_univ _)
        rcases mul_eq_zero.1 hz2 with h3 | h3
        · exact absurd h3 (mul_pos (hapos i) (hapos k)).ne'
        · rcases mul_eq_zero.1 h3 with h4 | h4
          · by_contra hne2
            rcases lt_or_gt_of_ne hne2 with h5 | h5
            · exact absurd (sub_eq_zero.1 h4) (exp_mono' hK E h5).ne
            · exact absurd (sub_eq_zero.1 h4) (exp_mono' hK E h5).ne'
          · exact sub_eq_zero.1 h4
      · exact absurd h0 (mul_pos hTb hTa).ne'
    · intro h
      have : (fun i => a i * e i) = fun i => e ⟨0, hr⟩ * a i := by
        funext i; simp only [he]; rw [h i ⟨0, hr⟩, mul_comm]
      rw [this]
      exact scale_inv hK A a _ (hepos _).ne' hTa.ne'


lemma p1alg (t : L) (h : 1 + t ≠ 0) (z : Fin 1) :
    algMoment K (p1Config K) (p1Point K t) z = t / (1 + t) := by
  have hT : ∑ i, p1Point K t i ≠ 0 := by
    rw [Fin.sum_univ_two]
    change K.one + t ≠ 0
    rwa [hK.one]
  rw [algMoment_eq hK _ _ hT, Fin.sum_univ_two, Fin.sum_univ_two]
  change (K.one * K.zero + t * K.one) / (K.one + t) = t / (1 + t)
  rw [hK.one, hK.zero]
  ring

lemma p1symp (t : L) :
    sympMoment K (p1Config K) (p1Point K t) = algMoment K (p1Config K) (p1Point K (K.mul t t)) := by
  unfold sympMoment
  congr 1
  funext i
  fin_cases i
  · change K.mul K.one K.one = K.one
    exact K.one_mul _
  · rfl

lemma gpart4 :
      let two := K.add K.one K.one
      let zeroIdx : Fin 1 := ⟨0, by omega⟩
      algMoment K (p1Config K) (p1Point K two) zeroIdx ≠
        sympMoment K (p1Config K) (p1Point K two) zeroIdx ∧
      (∀ t : L,
        sympMoment K (p1Config K) (p1Point K t) zeroIdx =
          algMoment K (p1Config K) (p1Point K (K.mul t t)) zeroIdx) ∧
      (∀ y : L, K.lt K.zero y → K.lt y K.one →
        algMoment K (p1Config K) (p1Point K (fdiv K y (fsub K K.one y))) zeroIdx = y) ∧
      (∀ t : L, K.lt K.zero t →
        let y := algMoment K (p1Config K) (p1Point K t) zeroIdx
        K.lt K.zero y ∧ K.lt y K.one ∧ fdiv K y (fsub K K.one y) = t) := by
  intro two zeroIdx
  refine ⟨?_, fun t => congrFun (p1symp hK t) zeroIdx, ?_, ?_⟩
  · rw [p1symp hK]
    have h2 : two = 2 := by simp only [two, hK.add, hK.one]; norm_num
    rw [h2, hK.mul, p1alg hK _ (by norm_num), p1alg hK _ (by norm_num)]
    norm_num
  · intro y h0 h1
    rw [hK.lt, hK.zero] at h0
    rw [hK.lt, hK.one] at h1
    have h3 : (1 : L) - y ≠ 0 := (sub_pos.2 h1).ne'
    rw [fsub_eq hK, hK.one, fdiv_eq hK h3]
    have hpos : 0 < y / (1 - y) := div_pos h0 (sub_pos.2 h1)
    rw [p1alg hK _ (by positivity)]
    field_simp
    ring
  · intro t ht
    rw [hK.lt, hK.zero] at ht
    intro y
    have hy : y = t / (1 + t) := p1alg hK _ (by positivity) _
    have hy1 : y < 1 := by rw [hy, div_lt_one (by positivity)]; linarith
    refine ⟨?_, ?_, ?_⟩
    · rw [hK.lt, hK.zero, hy]; positivity
    · rw [hK.lt, hK.one]; exact hy1
    · have h3 : (1 : L) - y ≠ 0 := (sub_pos.2 hy1).ne'
      rw [fsub_eq hK, hK.one, fdiv_eq hK h3, hy]
      have h4 : (1 : L) + t ≠ 0 := by positivity
      field_simp
      ring

end Gen

end OMA.S_mo_385298.Pf

open OMA.S_mo_385298.Pf in
theorem OMA.solution : type_of% @OMA.S_mo_385298.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro F K r n A
    letI := fieldOf K
    letI := orderOf K
    haveI := strictOf K
    exact gpart1 (compatOf K) r n A
  · intro F K r n A w c m M
    letI := fieldOf K
    letI := orderOf K
    haveI := strictOf K
    exact gpart2 (compatOf K) r n A w c m M
  · intro F K E r n A α β
    letI := fieldOf K
    letI := orderOf K
    haveI := strictOf K
    exact gpart3 (compatOf K) E r n A α β
  · intro F K
    letI := fieldOf K
    letI := orderOf K
    haveI := strictOf K
    exact gpart4 (compatOf K)
