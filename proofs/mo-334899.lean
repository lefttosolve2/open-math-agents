import OMAStatements.S_mo_334899
import Mathlib

/-
Let n = m + 1, and let K be a field in which 2 is not zero. We compute the rank over K of the matrix A with A(s, t) = 1 if s^(-1) t is an n-cycle and 0 otherwise.
1. For x in {0, ..., m} let r(x) in K^m be the unit vector with index x if x < m, and r(m) = 0. For a permutation s let Q(s) be the m by m matrix with
   rows r(s(i)) - r(s(m)), i < m. Then (r(x) - r(y)) Q(s) = r(s(x)) - r(s(y)), so Q(s) Q(t) = Q(t s) up to the order, and Q(s) is invertible.
2. Let g = s^(-1) t. The matrix with rows r(s(j)) - r(t(j)), j < m, is the product of the matrix N(g) with rows r(j) - r(g(j)) and of Q(s).
   If g is an n-cycle, then N(g) is upper triangular with ones on the diagonal in the order g(m), g(g(m)), ..., so det N(g) = 1. Otherwise there is a nonempty g-invariant
   set that does not contain m; the sum of the rows of N(g) with index in this set is zero, so det N(g) = 0. Hence A(s, t) = det(r(s(j)) - r(t(j))) / det Q(s).
3. The determinant is multilinear in the rows. So det(r(s(j)) - r(t(j))) is the sum over the subsets J of {0, ..., m - 1} of sign(J) times the determinant D(J, s, t) with rows r(s(j))
   for j in J and r(t(j)) for the other j. For every pair (J, I) of subsets of the same size choose a permutation b = b(J, I) of {0, ..., m - 1} with b(J) = I.
   Laplace expansion: D(J, s, t) is the sum over I of D(J, s, b) sign(b) D(J, b, t). So A = X Y, where the columns of X and the rows of Y are indexed by the pairs (J, I).
4. The columns of X are linearly independent: let G(f) be a linear combination of the D(J, f, b), for maps f from {0, ..., m - 1} to {0, ..., m}, and suppose that G vanishes at all permutations.
   If f(a) = f(b) = m and c, d are two values, then 2 G(f) is the sum of the four values of G at the maps with one of f(a), f(b) replaced by c or d, minus the two values at
   the maps with (f(a), f(b)) replaced by (c, d) and by (d, c). Since 2 is invertible, induction on the number of j with f(j) = m shows that G(f) = 0 for all f
   that are injective outside of the value m. With f = b(J, I) on J and f = m outside of J, induction on the size of J shows that the coefficient of (J, I) is zero.
   In the same way the rows of Y are linearly independent.
5. So the rank of A is the number of the pairs (J, I), which is binomial(2m, m) and does not depend on K. The fields Z/p with p odd and Q give the statement.
Reference: MathOverflow question 334899. We are not aware of an earlier proof.
Credit: the Lean proof is by yohann-bearzi (Claude Opus 5.5 in Claude Code).
-/

namespace M2.p334899

open Finset

/-- The row of a point of `Fin (m + 1)`; the last point gives zero. -/
noncomputable def r (K : Type) [Field K] {m : ℕ} (x : Fin (m + 1)) : Fin m → K :=
  fun i => if x = Fin.castSucc i then 1 else 0

lemma r_last (K : Type) [Field K] {m : ℕ} : r K (Fin.last m) = 0 := by
  funext i
  unfold r
  rw [if_neg (Fin.castSucc_lt_last i).ne']
  rfl

lemma r_castSucc (K : Type) [Field K] {m : ℕ} (i : Fin m) : r K (Fin.castSucc i) = Pi.single i 1 := by
  funext j
  unfold r
  rw [Pi.single_apply]
  by_cases h : i = j
  · rw [if_pos (by rw [h]), if_pos h.symm]
  · rw [if_neg (fun h' => h (Fin.castSucc_injective m h')), if_neg (fun h' => h h'.symm)]

/-- The determinant with rows `r (f j)` for `j` in `J` and `w j` otherwise. -/
noncomputable def mix (K : Type) [Field K] {m : ℕ} (J : Finset (Fin m)) (f : Fin m → Fin (m + 1))
    (w : Fin m → Fin m → K) : K :=
  Matrix.det (Matrix.of (fun j => if j ∈ J then r K (f j) else w j))

section

variable {K : Type} [Field K] {m : ℕ}

lemma mix_congr {J : Finset (Fin m)} {w : Fin m → Fin m → K} {f g : Fin m → Fin (m + 1)}
    (h : ∀ j ∈ J, f j = g j) : mix K J f w = mix K J g w := by
  unfold mix
  congr 2
  funext j
  by_cases hj : j ∈ J
  · rw [if_pos hj, if_pos hj, h j hj]
  · rw [if_neg hj, if_neg hj]

lemma mix_last {J : Finset (Fin m)} {w : Fin m → Fin m → K} {f : Fin m → Fin (m + 1)} (j : Fin m) (hj : j ∈ J)
    (hf : f j = Fin.last m) : mix K J f w = 0 := by
  unfold mix
  apply Matrix.det_eq_zero_of_row_eq_zero j
  intro i
  change (if j ∈ J then r K (f j) else w j) i = 0
  rw [if_pos hj, hf, r_last]
  rfl

lemma mix_swap {J : Finset (Fin m)} {w : Fin m → Fin m → K} {f : Fin m → Fin (m + 1)} {a b : Fin m} (hab : a ≠ b)
    (ha : a ∈ J) (hb : b ∈ J) (c d : Fin (m + 1)) :
    mix K J (Function.update (Function.update f a d) b c) w
      = - mix K J (Function.update (Function.update f a c) b d) w := by
  have h := (Matrix.detRowAlternating (n := Fin m) (R := K)).map_swap
    (fun j => if j ∈ J then r K (Function.update (Function.update f a c) b d j) else w j) hab
  change (Matrix.detRowAlternating (n := Fin m) (R := K))
      (fun j => if j ∈ J then r K (Function.update (Function.update f a d) b c j) else w j) =
    - (Matrix.detRowAlternating (n := Fin m) (R := K))
      (fun j => if j ∈ J then r K (Function.update (Function.update f a c) b d j) else w j)
  rw [← h]
  congr 1
  funext j
  rw [Function.comp_apply]
  by_cases h1 : j = a
  · subst h1
    rw [Equiv.swap_apply_left, if_pos ha, if_pos hb, Function.update_self, Function.update_of_ne hab,
      Function.update_self]
  · by_cases h2 : j = b
    · subst h2
      rw [Equiv.swap_apply_right, if_pos ha, if_pos hb, Function.update_self, Function.update_of_ne hab,
        Function.update_self]
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Function.update_of_ne h2, Function.update_of_ne h1,
        Function.update_of_ne h2, Function.update_of_ne h1]

lemma mix_identity (J : Finset (Fin m)) (w : Fin m → Fin m → K) (f : Fin m → Fin (m + 1)) {a b : Fin m} (hab : a ≠ b)
    (ha : f a = Fin.last m) (hb : f b = Fin.last m) (c d : Fin (m + 1)) :
    2 * mix K J f w = mix K J (Function.update f a c) w + mix K J (Function.update f a d) w
      + mix K J (Function.update f b c) w + mix K J (Function.update f b d) w
      - mix K J (Function.update (Function.update f a c) b d) w
      - mix K J (Function.update (Function.update f a d) b c) w := by
  by_cases hA : a ∈ J
  · by_cases hB : b ∈ J
    · rw [mix_swap hab hA hB c d, mix_last a hA ha,
        mix_last (f := Function.update f a c) b hB (by rw [Function.update_of_ne hab.symm]; exact hb),
        mix_last (f := Function.update f a d) b hB (by rw [Function.update_of_ne hab.symm]; exact hb),
        mix_last (f := Function.update f b c) a hA (by rw [Function.update_of_ne hab]; exact ha),
        mix_last (f := Function.update f b d) a hA (by rw [Function.update_of_ne hab]; exact ha)]
      ring
    · have h : ∀ (g : Fin m → Fin (m + 1)) (x : Fin (m + 1)), mix K J (Function.update g b x) w = mix K J g w := by
        intro g x
        apply mix_congr
        intro j hj
        rw [Function.update_of_ne]
        rintro rfl
        exact hB hj
      rw [h, h, h, h]
      ring
  · have h : ∀ (x : Fin (m + 1)), mix K J (Function.update f a x) w = mix K J f w := by
      intro x
      apply mix_congr
      intro j hj
      rw [Function.update_of_ne]
      rintro rfl
      exact hA hj
    have h' : ∀ (x y : Fin (m + 1)), mix K J (Function.update (Function.update f a x) b y) w
        = mix K J (Function.update f b y) w := by
      intro x y
      apply mix_congr
      intro j hj
      have hja : j ≠ a := by
        rintro rfl
        exact hA hj
      by_cases hjb : j = b
      · subst hjb
        rw [Function.update_self, Function.update_self]
      · rw [Function.update_of_ne hjb, Function.update_of_ne hjb, Function.update_of_ne hja]
    rw [h, h, h', h']
    ring

/-- Injective outside of the value `Fin.last m`. -/
def PI (f : Fin m → Fin (m + 1)) : Prop := ∀ i j, f i = f j → f i ≠ Fin.last m → i = j

/-- The indices with value `Fin.last m`. -/
def lasts (f : Fin m → Fin (m + 1)) : Finset (Fin m) := Finset.univ.filter (fun j => f j = Fin.last m)

lemma upd {f : Fin m → Fin (m + 1)} (hf : PI f) {a : Fin m} (ha : f a = Fin.last m) {c : Fin (m + 1)}
    (hc : ∀ j, f j ≠ c) (hcl : c ≠ Fin.last m) :
    PI (Function.update f a c) ∧ (lasts (Function.update f a c)).card < (lasts f).card := by
  constructor
  · intro i j hij hi
    by_cases h1 : i = a
    · by_cases h2 : j = a
      · rw [h1, h2]
      · rw [h1, Function.update_self, Function.update_of_ne h2] at hij
        exact absurd hij.symm (hc j)
    · rw [Function.update_of_ne h1] at hij hi
      by_cases h2 : j = a
      · rw [h2, Function.update_self] at hij
        exact absurd hij (hc i)
      · rw [Function.update_of_ne h2] at hij
        exact hf i j hij hi
  · apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨a, ?_, ?_⟩
      · unfold lasts
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, ha⟩
      · unfold lasts
        rw [Finset.mem_filter, Function.update_self]
        exact fun h => hcl h.2
    · intro j hj
      unfold lasts at hj ⊢
      rw [Finset.mem_filter] at hj ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      by_cases h1 : j = a
      · rw [h1]
        exact ha
      · have h2 := hj.2
        rw [Function.update_of_ne h1] at h2
        exact h2

lemma unused {f : Fin m → Fin (m + 1)} (hf : 1 < (lasts f).card) :
    ∃ c d : Fin (m + 1), c ≠ d ∧ (∀ j, f j ≠ c) ∧ (∀ j, f j ≠ d) := by
  classical
  have h1 : (Finset.univ.image f) ⊆ insert (Fin.last m) (Finset.image f ((lasts f)ᶜ)) := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨j, _, rfl⟩ := hx
    rw [Finset.mem_insert]
    by_cases h : f j = Fin.last m
    · exact Or.inl h
    · refine Or.inr (Finset.mem_image_of_mem f ?_)
      rw [Finset.mem_compl]
      unfold lasts
      rw [Finset.mem_filter]
      exact fun h' => h h'.2
  have h2 : (Finset.univ.image f).card ≤ (m - (lasts f).card) + 1 := by
    refine (Finset.card_le_card h1).trans ((Finset.card_insert_le _ _).trans ?_)
    refine Nat.add_le_add_right (Finset.card_image_le.trans (le_of_eq ?_)) 1
    rw [Finset.card_compl, Fintype.card_fin]
  have h3 : (lasts f).card ≤ m := by
    have := Finset.card_le_univ (lasts f)
    rwa [Fintype.card_fin] at this
  have h4 : 1 < ((Finset.univ.image f)ᶜ).card := by
    rw [Finset.card_compl, Fintype.card_fin]
    omega
  obtain ⟨c, hc, d, hd, hcd⟩ := Finset.one_lt_card.1 h4
  rw [Finset.mem_compl, Finset.mem_image] at hc hd
  exact ⟨c, d, hcd, fun j h => hc ⟨j, Finset.mem_univ _, h⟩, fun j h => hd ⟨j, Finset.mem_univ _, h⟩⟩

/-- The sign of a permutation as an element of the field. -/
noncomputable def sg (K : Type) [Field K] (π : Equiv.Perm (Fin m)) : K := ((Equiv.Perm.sign π : ℤ) : K)

lemma sg_mul_self (π : Equiv.Perm (Fin m)) : sg K π * sg K π = 1 := by
  unfold sg
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> rw [h] <;> norm_num

lemma sg_ne_zero (π : Equiv.Perm (Fin m)) : sg K π ≠ 0 := by
  intro h
  have := sg_mul_self (K := K) π
  rw [h, zero_mul] at this
  exact zero_ne_one this

/-- The unit rows of a permutation. -/
noncomputable def ur (K : Type) [Field K] (β : Equiv.Perm (Fin m)) : Fin m → Fin m → K := fun j => Pi.single (β j) 1

lemma det_ur (β : Equiv.Perm (Fin m)) : Matrix.det (Matrix.of (ur K β)) = sg K β := by
  have h := Matrix.det_permute β (1 : Matrix (Fin m) (Fin m) K)
  rw [Matrix.det_one, mul_one] at h
  unfold sg
  rw [← h]
  congr 1
  ext j i
  change (Pi.single (β j) (1 : K) : Fin m → K) i = (1 : Matrix (Fin m) (Fin m) K) (β j) i
  rw [Pi.single_apply, Matrix.one_apply]
  by_cases h1 : β j = i
  · rw [if_pos h1, if_pos h1.symm]
  · rw [if_neg h1, if_neg (fun h2 => h1 h2.symm)]

lemma indep {T : Type} [Fintype T] (J : T → Finset (Fin m)) (β : T → Equiv.Perm (Fin m))
    (hinj : ∀ t t', J t = J t' → (∀ i, (β t').symm i ∈ J t' → (β t).symm i ∈ J t) → t = t')
    (h2 : (2 : K) ≠ 0) (c : T → K)
    (h : ∀ σ : Equiv.Perm (Fin (m + 1)), ∑ t, c t * mix K (J t) (fun j => σ (Fin.castSucc j)) (ur K (β t)) = 0) :
    ∀ t, c t = 0 := by
  classical
  have hG : ∀ k, ∀ f : Fin m → Fin (m + 1), PI f → (lasts f).card = k →
      ∑ t, c t * mix K (J t) f (ur K (β t)) = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro f hf hk
      by_cases h1 : 1 < (lasts f).card
      · obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 h1
        obtain ⟨x, y, hxy, hx, hy⟩ := unused h1
        have ha' : f a = Fin.last m := (Finset.mem_filter.1 ha).2
        have hb' : f b = Fin.last m := (Finset.mem_filter.1 hb).2
        have hxl : x ≠ Fin.last m := fun h => hx a (by rw [h, ha'])
        have hyl : y ≠ Fin.last m := fun h => hy a (by rw [h, ha'])
        have k1 := upd hf ha' hx hxl
        have k2 := upd hf ha' hy hyl
        have k3 := upd hf hb' hx hxl
        have k4 := upd hf hb' hy hyl
        have k5 := upd (f := Function.update f a x) k1.1 (a := b) (by rw [Function.update_of_ne hab.symm]; exact hb')
          (c := y) (by
            intro j
            by_cases hj : j = a
            · rw [hj, Function.update_self]
              exact hxy
            · rw [Function.update_of_ne hj]
              exact hy j) hyl
        have k6 := upd (f := Function.update f a y) k2.1 (a := b) (by rw [Function.update_of_ne hab.symm]; exact hb')
          (c := x) (by
            intro j
            by_cases hj : j = a
            · rw [hj, Function.update_self]
              exact hxy.symm
            · rw [Function.update_of_ne hj]
              exact hx j) hxl
        have g1 := ih _ (by omega) _ k1.1 rfl
        have g2 := ih _ (by omega) _ k2.1 rfl
        have g3 := ih _ (by omega) _ k3.1 rfl
        have g4 := ih _ (by omega) _ k4.1 rfl
        have g5 := ih _ (by omega) _ k5.1 rfl
        have g6 := ih _ (by omega) _ k6.1 rfl
        have hsum : 2 * ∑ t, c t * mix K (J t) f (ur K (β t)) =
            ∑ t, c t * mix K (J t) (Function.update f a x) (ur K (β t))
            + ∑ t, c t * mix K (J t) (Function.update f a y) (ur K (β t))
            + ∑ t, c t * mix K (J t) (Function.update f b x) (ur K (β t))
            + ∑ t, c t * mix K (J t) (Function.update f b y) (ur K (β t))
            - ∑ t, c t * mix K (J t) (Function.update (Function.update f a x) b y) (ur K (β t))
            - ∑ t, c t * mix K (J t) (Function.update (Function.update f a y) b x) (ur K (β t)) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
            ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro t _
          have hid := mix_identity (J t) (ur K (β t)) f hab ha' hb' x y
          linear_combination (c t) * hid
        rw [g1, g2, g3, g4, g5, g6] at hsum
        have h0 : 2 * ∑ t, c t * mix K (J t) f (ur K (β t)) = 0 := by
          rw [hsum]
          ring
        rcases mul_eq_zero.1 h0 with h3 | h3
        · exact absurd h3 h2
        · exact h3
      · have hfi : Function.Injective f := by
          intro i j hij
          by_cases hi : f i = Fin.last m
          · have h3 : (lasts f).card ≤ 1 := not_lt.1 h1
            apply Finset.card_le_one.1 h3
            · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩
            · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hij ▸ hi⟩
          · exact hf i j hij hi
        obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair (Fin.castSucc : Fin m → Fin (m + 1)) f
          (Fin.castSucc_injective m) hfi
        have h3 := h σ
        have h4 : (fun j => σ (Fin.castSucc j)) = f := funext hσ
        rw [h4] at h3
        exact h3
  have key : ∀ k, ∀ t0, (J t0).card = k → c t0 = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro t0 ht0
      let f : Fin m → Fin (m + 1) := fun j => if j ∈ J t0 then Fin.castSucc (β t0 j) else Fin.last m
      have hfpos : ∀ j, j ∈ J t0 → f j = Fin.castSucc (β t0 j) := fun j hj => if_pos hj
      have hfneg : ∀ j, j ∉ J t0 → f j = Fin.last m := fun j hj => if_neg hj
      have hf : PI f := by
        intro i j hij hi
        have hi' : i ∈ J t0 := by
          by_contra hcon
          exact hi (hfneg i hcon)
        have hj' : j ∈ J t0 := by
          by_contra hcon
          exact hi (hij.trans (hfneg j hcon))
        rw [hfpos i hi', hfpos j hj'] at hij
        exact (β t0).injective (Fin.castSucc_injective m hij)
      have h0 := hG _ f hf rfl
      rw [Finset.sum_eq_single t0] at h0
      · have hv : mix K (J t0) f (ur K (β t0)) = sg K (β t0) := by
          rw [← det_ur]
          unfold mix
          congr 2
          funext j
          by_cases hj : j ∈ J t0
          · rw [if_pos hj, hfpos j hj, r_castSucc]
            rfl
          · rw [if_neg hj]
        rw [hv] at h0
        rcases mul_eq_zero.1 h0 with h3 | h3
        · exact h3
        · exact absurd h3 (sg_ne_zero _)
      · intro t _ htt
        by_cases hsub : J t ⊆ J t0
        · by_cases heq : J t = J t0
          · have hex : ∃ i, (β t0).symm i ∈ J t0 ∧ (β t).symm i ∉ J t := by
              by_contra hcon
              push Not at hcon
              exact htt (hinj t t0 heq hcon)
            obtain ⟨i, hi0, hi⟩ := hex
            have hz : mix K (J t) f (ur K (β t)) = 0 := by
              unfold mix
              have hne : (β t0).symm i ≠ (β t).symm i := by
                intro hcon
                rw [hcon, ← heq] at hi0
                exact hi hi0
              apply Matrix.det_zero_of_row_eq hne
              change (if (β t0).symm i ∈ J t then r K (f ((β t0).symm i)) else ur K (β t) ((β t0).symm i)) =
                (if (β t).symm i ∈ J t then r K (f ((β t).symm i)) else ur K (β t) ((β t).symm i))
              have hi0' : (β t0).symm i ∈ J t := by
                rw [heq]
                exact hi0
              rw [if_pos hi0', if_neg hi, hfpos _ hi0, r_castSucc, Equiv.apply_symm_apply]
              unfold ur
              rw [Equiv.apply_symm_apply]
            rw [hz, mul_zero]
          · have hlt : (J t).card < (J t0).card :=
              Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hsub, heq⟩)
            rw [ih _ (by omega) t rfl, zero_mul]
        · rw [Finset.not_subset] at hsub
          obtain ⟨j, hj, hj0⟩ := hsub
          rw [mix_last j hj (hfneg j hj0), mul_zero]
      · intro hcon
        exact absurd (Finset.mem_univ _) hcon
  intro t
  exact key _ t rfl

/-- The pairs of subsets of the same size. -/
abbrev T (m : ℕ) : Type := (J : Finset (Fin m)) × {I : Finset (Fin m) // I.card = J.card}

lemma exists_b (J : Finset (Fin m)) (I : {I : Finset (Fin m) // I.card = J.card}) :
    ∃ β : Equiv.Perm (Fin m), ∀ i, β.symm i ∈ J ↔ i ∈ I.1 := by
  obtain ⟨β, hβ⟩ := Equiv.Perm.exists_map_finset_eq J I.1 I.2.symm
  refine ⟨β, fun i => ?_⟩
  rw [← hβ, Finset.mem_map]
  constructor
  · intro h
    exact ⟨β.symm i, h, β.apply_symm_apply i⟩
  · rintro ⟨j, hj, rfl⟩
    change β.symm (β j) ∈ J
    rw [Equiv.symm_apply_apply]
    exact hj

/-- The chosen permutation that maps `J` to `I`. -/
noncomputable def b (J : Finset (Fin m)) (I : {I : Finset (Fin m) // I.card = J.card}) : Equiv.Perm (Fin m) :=
  Classical.choose (exists_b J I)

lemma b_spec (J : Finset (Fin m)) (I : {I : Finset (Fin m) // I.card = J.card}) (i : Fin m) :
    (b J I).symm i ∈ J ↔ i ∈ I.1 := Classical.choose_spec (exists_b J I) i

/-- Laplace expansion. -/
lemma laplace (J : Finset (Fin m)) (σ : Equiv.Perm (Fin (m + 1))) (w : Fin m → Fin m → K) :
    mix K J (fun j => σ (Fin.castSucc j)) w =
      ∑ I : {I : Finset (Fin m) // I.card = J.card},
        mix K J (fun j => σ (Fin.castSucc j)) (ur K (b J I)) *
          (sg K (b J I) * mix K J (fun j => Fin.castSucc (b J I j)) w) := by
  classical
  by_cases hl : ∃ j ∈ J, σ (Fin.castSucc j) = Fin.last m
  · obtain ⟨j, hj, hjl⟩ := hl
    rw [mix_last j hj hjl]
    symm
    apply Finset.sum_eq_zero
    intro I _
    rw [mix_last j hj hjl, zero_mul]
  · push Not at hl
    let s : Fin m → Fin m := fun j =>
      if h : σ (Fin.castSucc j) = Fin.last m then j else (σ (Fin.castSucc j)).castPred h
    have hs : ∀ j ∈ J, Fin.castSucc (s j) = σ (Fin.castSucc j) := by
      intro j hj
      change Fin.castSucc (if h : σ (Fin.castSucc j) = Fin.last m then j else (σ (Fin.castSucc j)).castPred h) = _
      rw [dif_neg (hl j hj), Fin.castSucc_castPred]
    have hsi : Set.InjOn s (J : Set (Fin m)) := by
      intro i hi j hj hij
      have h1 : σ (Fin.castSucc i) = σ (Fin.castSucc j) := by
        rw [← hs i hi, ← hs j hj, hij]
      exact Fin.castSucc_injective m (σ.injective h1)
    let I0 : {I : Finset (Fin m) // I.card = J.card} := ⟨J.image s, Finset.card_image_of_injOn hsi⟩
    rw [Finset.sum_eq_single I0]
    · -- the main term
      let p : Fin m → Fin m := fun j => if j ∈ J then (b J I0).symm (s j) else j
      have hp1 : ∀ j ∈ J, p j = (b J I0).symm (s j) := fun j hj => if_pos hj
      have hp2 : ∀ j, j ∉ J → p j = j := fun j hj => if_neg hj
      have hpJ : ∀ j ∈ J, p j ∈ J := by
        intro j hj
        rw [hp1 j hj, b_spec]
        exact Finset.mem_image_of_mem s hj
      have hpi : Function.Injective p := by
        intro i j hij
        by_cases hi : i ∈ J
        · by_cases hj : j ∈ J
          · rw [hp1 i hi, hp1 j hj] at hij
            exact hsi hi hj ((b J I0).symm.injective hij)
          · exfalso
            apply hj
            rw [← hp2 j hj, ← hij]
            exact hpJ i hi
        · by_cases hj : j ∈ J
          · exfalso
            apply hi
            rw [← hp2 i hi, hij]
            exact hpJ j hj
          · rw [hp2 i hi, hp2 j hj] at hij
            exact hij
      let π : Equiv.Perm (Fin m) := Equiv.ofBijective p (Finite.injective_iff_bijective.1 hpi)
      have hπ : ∀ j, π j = p j := fun j => rfl
      have hmix : ∀ w' : Fin m → Fin m → K, mix K J (fun j => σ (Fin.castSucc j)) w' =
          sg K π * mix K J (fun j => Fin.castSucc (b J I0 j)) w' := by
        intro w'
        have h := Matrix.det_permute π
          (Matrix.of (fun j => if j ∈ J then r K (Fin.castSucc (b J I0 j)) else w' j) : Matrix (Fin m) (Fin m) K)
        unfold mix sg
        rw [← h]
        congr 1
        funext j
        change (if j ∈ J then r K (σ (Fin.castSucc j)) else w' j) =
          (if π j ∈ J then r K (Fin.castSucc (b J I0 (π j))) else w' (π j))
        rw [hπ]
        by_cases hj : j ∈ J
        · rw [if_pos hj, if_pos (hpJ j hj), hp1 j hj, Equiv.apply_symm_apply, hs j hj]
        · rw [hp2 j hj, if_neg hj, if_neg hj]
      have hone : mix K J (fun j => Fin.castSucc (b J I0 j)) (ur K (b J I0)) = sg K (b J I0) := by
        rw [← det_ur]
        unfold mix
        congr 2
        funext j
        by_cases hj : j ∈ J
        · rw [if_pos hj, r_castSucc]
          rfl
        · rw [if_neg hj]
      rw [hmix w, hmix (ur K (b J I0)), hone]
      have hsq := sg_mul_self (K := K) (b J I0)
      linear_combination (-(sg K π * mix K J (fun j => Fin.castSucc (b J I0 j)) w)) * hsq
    · intro I _ hI
      have hex : ∃ i ∈ I0.1, i ∉ I.1 := by
        by_contra hcon
        push Not at hcon
        apply hI
        apply Subtype.ext
        symm
        exact Finset.eq_of_subset_of_card_le (fun i hi => hcon i hi) (le_of_eq (I.2.trans I0.2.symm))
      obtain ⟨i, hi0, hi⟩ := hex
      obtain ⟨j, hj, hji⟩ := Finset.mem_image.1 hi0
      have hnot : (b J I).symm i ∉ J := fun hcon => hi ((b_spec J I i).1 hcon)
      have hz : mix K J (fun j => σ (Fin.castSucc j)) (ur K (b J I)) = 0 := by
        unfold mix
        have hne : j ≠ (b J I).symm i := by
          intro hcon
          exact hnot (hcon ▸ hj)
        apply Matrix.det_zero_of_row_eq hne
        change (if j ∈ J then r K (σ (Fin.castSucc j)) else ur K (b J I) j) =
          (if (b J I).symm i ∈ J then r K (σ (Fin.castSucc ((b J I).symm i))) else ur K (b J I) ((b J I).symm i))
        rw [if_pos hj, if_neg hnot, ← hs j hj, hji, r_castSucc]
        unfold ur
        rw [Equiv.apply_symm_apply]
      rw [hz, zero_mul]
    · intro hcon
      exact absurd (Finset.mem_univ _) hcon

/-- The sign of a subset. -/
noncomputable def eps (K : Type) [Field K] (J : Finset (Fin m)) : K := ∏ i, (if i ∈ J then (1 : K) else -1)

lemma eps_ne_zero (J : Finset (Fin m)) : eps K J ≠ 0 := by
  unfold eps
  rw [Finset.prod_ne_zero_iff]
  intro i _
  by_cases h : i ∈ J
  · rw [if_pos h]
    exact one_ne_zero
  · rw [if_neg h]
    exact neg_ne_zero.2 one_ne_zero

/-- Multilinear expansion. -/
lemma expand (s t : Fin m → Fin (m + 1)) :
    Matrix.det (Matrix.of (fun j => r K (s j) - r K (t j))) =
      ∑ J : Finset (Fin m), eps K J * mix K J s (fun j => r K (t j)) := by
  have h := (Matrix.detRowAlternating (n := Fin m) (R := K)).map_add_univ (fun j => r K (s j)) (fun j => - r K (t j))
  have h1 : Matrix.det (Matrix.of (fun j => r K (s j) - r K (t j))) =
      (Matrix.detRowAlternating (n := Fin m) (R := K)) ((fun j => r K (s j)) + (fun j => - r K (t j))) := by
    change (Matrix.detRowAlternating (n := Fin m) (R := K)) (fun j => r K (s j) - r K (t j)) = _
    congr 1
    funext j
    rw [Pi.add_apply, sub_eq_add_neg]
  rw [h1, h]
  apply Finset.sum_congr rfl
  intro J _
  have h2 := Matrix.det_mul_column (fun j => if j ∈ J then (1 : K) else -1)
    (Matrix.of (fun j => if j ∈ J then r K (s j) else r K (t j)) : Matrix (Fin m) (Fin m) K)
  unfold eps mix
  rw [← h2]
  change (Matrix.detRowAlternating (n := Fin m) (R := K)) _ = (Matrix.detRowAlternating (n := Fin m) (R := K)) _
  congr 1
  funext j i
  by_cases hj : j ∈ J
  · rw [Finset.piecewise_eq_of_mem _ _ _ hj]
    change r K (s j) i = (if j ∈ J then (1 : K) else -1) * (if j ∈ J then r K (s j) else r K (t j)) i
    rw [if_pos hj, if_pos hj, one_mul]
  · rw [Finset.piecewise_eq_of_notMem _ _ _ hj]
    change - r K (t j) i = (if j ∈ J then (1 : K) else -1) * (if j ∈ J then r K (s j) else r K (t j)) i
    rw [if_neg hj, if_neg hj, neg_one_mul]

end

section

variable {m : ℕ}

/-- The matrix of a permutation on the differences of the unit vectors. -/
noncomputable def Q (K : Type) [Field K] (σ : Equiv.Perm (Fin (m + 1))) : Matrix (Fin m) (Fin m) K :=
  Matrix.of (fun i => r K (σ (Fin.castSucc i)) - r K (σ (Fin.last m)))

variable {K : Type} [Field K]

open Matrix in
lemma r_vecMul_Q (σ : Equiv.Perm (Fin (m + 1))) (x : Fin (m + 1)) :
    (r K x) ᵥ* (Q K σ) = r K (σ x) - r K (σ (Fin.last m)) := by
  induction x using Fin.lastCases with
  | last => rw [r_last, Matrix.zero_vecMul, sub_self]
  | cast i =>
    rw [r_castSucc]
    funext k
    rw [Matrix.vecMul, single_dotProduct, one_mul]
    rfl

lemma Q_mul (σ ρ : Equiv.Perm (Fin (m + 1))) : Q K ρ * Q K σ = Q K (σ * ρ) := by
  funext i
  have h : (Q K ρ * Q K σ) i = Matrix.vecMul (r K (ρ (Fin.castSucc i)) - r K (ρ (Fin.last m))) (Q K σ) := rfl
  rw [h, Matrix.sub_vecMul, r_vecMul_Q, r_vecMul_Q]
  change _ = r K (σ (ρ (Fin.castSucc i))) - r K (σ (ρ (Fin.last m)))
  abel

lemma Q_one : Q K (1 : Equiv.Perm (Fin (m + 1))) = 1 := by
  funext i
  change r K (Fin.castSucc i) - r K (Fin.last m) = _
  rw [r_last, sub_zero, r_castSucc]
  funext j
  rw [Pi.single_apply, Matrix.one_apply]
  by_cases h : i = j
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg (fun h' => h h'.symm)]

lemma det_Q_ne_zero (σ : Equiv.Perm (Fin (m + 1))) : (Q K σ).det ≠ 0 := by
  intro h
  have h1 := Q_mul (K := K) σ σ⁻¹
  rw [mul_inv_cancel, Q_one] at h1
  have h2 := congrArg Matrix.det h1
  rw [Matrix.det_mul, h, mul_zero, Matrix.det_one] at h2
  exact zero_ne_one h2

/-- The matrix with rows `r j - r (g j)`. -/
noncomputable def N (K : Type) [Field K] (g : Equiv.Perm (Fin (m + 1))) : Matrix (Fin m) (Fin m) K :=
  Matrix.of (fun j => r K (Fin.castSucc j) - r K (g (Fin.castSucc j)))

lemma N_mul_Q (σ τ : Equiv.Perm (Fin (m + 1))) :
    Matrix.of (fun j : Fin m => r K (σ (Fin.castSucc j)) - r K (τ (Fin.castSucc j))) = N K (σ⁻¹ * τ) * Q K σ := by
  funext j
  have h : (N K (σ⁻¹ * τ) * Q K σ) j =
      Matrix.vecMul (r K (Fin.castSucc j) - r K ((σ⁻¹ * τ) (Fin.castSucc j))) (Q K σ) := rfl
  rw [h, Matrix.sub_vecMul, r_vecMul_Q, r_vecMul_Q]
  have h1 : σ ((σ⁻¹ * τ) (Fin.castSucc j)) = τ (Fin.castSucc j) := by
    rw [← Equiv.Perm.mul_apply, mul_inv_cancel_left]
  rw [h1]
  change r K (σ (Fin.castSucc j)) - r K (τ (Fin.castSucc j)) = _
  abel

lemma det_N_one (g : Equiv.Perm (Fin (m + 1))) (hg : g.IsCycle) (hc : g.support.card = m + 1) : (N K g).det = 1 := by
  have hord : orderOf g = m + 1 := by rw [hg.orderOf, hc]
  have hsupp : ∀ x, g x ≠ x := by
    intro x
    have h1 : g.support = Finset.univ := by
      rw [← Finset.card_eq_iff_eq_univ, hc, Fintype.card_fin]
    have hx : x ∈ g.support := by
      rw [h1]
      exact Finset.mem_univ x
    exact Equiv.Perm.mem_support.1 hx
  have hmod : ∀ a c : ℕ, (g ^ a) (Fin.last m) = (g ^ c) (Fin.last m) → a % (m + 1) = c % (m + 1) := by
    intro a c hac
    have h1 : g ^ a = g ^ c := hg.pow_eq_pow_iff.2 ⟨Fin.last m, hsupp _, hac⟩
    rw [pow_eq_pow_iff_modEq, hord] at h1
    exact h1
  have hne : ∀ k : Fin m, (g ^ ((k : ℕ) + 1)) (Fin.last m) ≠ Fin.last m := by
    intro k hk
    have h1 := hmod ((k : ℕ) + 1) 0 (by rw [hk, pow_zero, Equiv.Perm.one_apply])
    have hk' := k.isLt
    rw [Nat.mod_eq_of_lt (show (k : ℕ) + 1 < m + 1 by omega), Nat.zero_mod] at h1
    omega
  let e0 : Fin m → Fin m := fun k => ((g ^ ((k : ℕ) + 1)) (Fin.last m)).castPred (hne k)
  have he0 : ∀ k, Fin.castSucc (e0 k) = (g ^ ((k : ℕ) + 1)) (Fin.last m) := fun k => Fin.castSucc_castPred _ _
  have hinj : Function.Injective e0 := by
    intro k l hkl
    have h1 := hmod ((k : ℕ) + 1) ((l : ℕ) + 1) (by rw [← he0, ← he0, hkl])
    have hk' := k.isLt
    have hl' := l.isLt
    rw [Nat.mod_eq_of_lt (show (k : ℕ) + 1 < m + 1 by omega),
      Nat.mod_eq_of_lt (show (l : ℕ) + 1 < m + 1 by omega)] at h1
    exact Fin.ext (by omega)
  let e : Fin m ≃ Fin m := Equiv.ofBijective e0 (Finite.injective_iff_bijective.1 hinj)
  have he : ∀ k, Fin.castSucc (e k) = (g ^ ((k : ℕ) + 1)) (Fin.last m) := he0
  have hentry : ∀ k l : Fin m, g (Fin.castSucc (e k)) = Fin.castSucc (e l) → (l : ℕ) = (k : ℕ) + 1 := by
    intro k l hkl
    rw [he, he, ← Equiv.Perm.mul_apply, ← pow_succ'] at hkl
    have h1 := hmod _ _ hkl
    have hk' := k.isLt
    have hl' := l.isLt
    rw [Nat.mod_eq_of_lt (show (l : ℕ) + 1 < m + 1 by omega)] at h1
    rcases Nat.lt_or_ge ((k : ℕ) + 1 + 1) (m + 1) with h2 | h2
    · rw [Nat.mod_eq_of_lt h2] at h1
      omega
    · have h3 : (k : ℕ) + 1 + 1 = m + 1 := by omega
      rw [h3, Nat.mod_self] at h1
      omega
  rw [← Matrix.det_submatrix_equiv_self e (N K g)]
  have hval : ∀ k l, ((N K g).submatrix e e) k l =
      (if k = l then 1 else 0) - (if g (Fin.castSucc (e k)) = Fin.castSucc (e l) then 1 else 0) := by
    intro k l
    change r K (Fin.castSucc (e k)) (e l) - r K (g (Fin.castSucc (e k))) (e l) = _
    have h1 : r K (Fin.castSucc (e k)) (e l) = if k = l then 1 else 0 := by
      unfold r
      by_cases h : k = l
      · rw [if_pos h, if_pos (by rw [h])]
      · rw [if_neg h, if_neg (fun h' => h (e.injective (Fin.castSucc_injective m h')))]
    rw [h1]
    rfl
  rw [Matrix.det_of_isUpperTriangular]
  · apply Finset.prod_eq_one
    intro k _
    have hk : ¬ (g (Fin.castSucc (e k)) = Fin.castSucc (e k)) := by
      intro h
      have := hentry k k h
      omega
    rw [hval, if_pos (rfl : k = k), if_neg hk, sub_zero]
  · intro k l hkl
    have hkl' : (l : ℕ) < (k : ℕ) := hkl
    have h1 : k ≠ l := by
      rintro rfl
      exact lt_irrefl _ hkl'
    have h3 : ¬ (g (Fin.castSucc (e k)) = Fin.castSucc (e l)) := by
      intro h
      have := hentry k l h
      omega
    rw [hval, if_neg h1, if_neg h3, sub_zero]

lemma det_N_zero (hm : 1 ≤ m) (g : Equiv.Perm (Fin (m + 1))) (hg : ¬ (g.IsCycle ∧ g.support.card = m + 1)) :
    (N K g).det = 0 := by
  classical
  have hex : ∃ x, ¬ g.SameCycle (Fin.last m) x := by
    by_contra hcon
    push Not at hcon
    have hall : ∀ x, g x ≠ x := by
      intro x hx
      have h1 : g.SameCycle x (Fin.last m) := (hcon x).symm
      have h2 := h1.eq_of_left hx
      have h3 : ∀ y, y = x := by
        intro y
        have h4 : g.SameCycle x y := h1.trans (hcon y)
        exact (h4.eq_of_left hx).symm
      have h5 : (0 : Fin (m + 1)) = Fin.last m := (h3 0).trans (h3 (Fin.last m)).symm
      have h6 := congrArg Fin.val h5
      simp only [Fin.val_zero, Fin.val_last] at h6
      omega
    apply hg
    constructor
    · refine ⟨Fin.last m, hall _, ?_⟩
      intro y _
      exact hcon y
    · have h1 : g.support = Finset.univ := by
        rw [Finset.eq_univ_iff_forall]
        intro x
        exact Equiv.Perm.mem_support.2 (hall x)
      rw [h1, Finset.card_univ, Fintype.card_fin]
  obtain ⟨x, hx⟩ := hex
  let Z : Fin (m + 1) → K := fun x => if g.SameCycle (Fin.last m) x then 0 else 1
  have hZlast : Z (Fin.last m) = 0 := if_pos (Equiv.Perm.SameCycle.refl g (Fin.last m))
  rw [← Matrix.exists_vecMul_eq_zero_iff]
  refine ⟨fun j => Z (Fin.castSucc j), ?_, ?_⟩
  · intro h
    have hxl : x ≠ Fin.last m := by
      rintro rfl
      exact hx (Equiv.Perm.SameCycle.refl g (Fin.last m))
    have h1 := congrFun h (x.castPred hxl)
    change Z (Fin.castSucc (x.castPred hxl)) = 0 at h1
    rw [Fin.castSucc_castPred] at h1
    have h2 : Z x = 1 := if_neg hx
    rw [h2] at h1
    exact one_ne_zero h1
  · funext k
    change ∑ j, Z (Fin.castSucc j) * (r K (Fin.castSucc j) k - r K (g (Fin.castSucc j)) k) = 0
    have h1 : ∀ h : Fin (m + 1) → Fin (m + 1), Function.Injective h → ∀ y, h y = Fin.castSucc k →
        ∑ j : Fin m, Z (Fin.castSucc j) * r K (h (Fin.castSucc j)) k = Z y := by
      intro h hh y hy
      have h2 : ∑ z : Fin (m + 1), Z z * r K (h z) k = Z y := by
        rw [Finset.sum_eq_single y]
        · unfold r
          rw [if_pos hy, mul_one]
        · intro z _ hz
          unfold r
          rw [if_neg, mul_zero]
          intro h3
          exact hz (hh (h3.trans hy.symm))
        · intro h3
          exact absurd (Finset.mem_univ _) h3
      rw [Fin.sum_univ_castSucc, hZlast, zero_mul, add_zero] at h2
      exact h2
    have h2 := h1 id Function.injective_id (Fin.castSucc k) rfl
    have h3 := h1 g g.injective (g.symm (Fin.castSucc k)) (g.apply_symm_apply _)
    have h4 : Z (g.symm (Fin.castSucc k)) = Z (Fin.castSucc k) := by
      change (if g.SameCycle (Fin.last m) (g.symm (Fin.castSucc k)) then (0 : K) else 1) =
        (if g.SameCycle (Fin.last m) (Fin.castSucc k) then (0 : K) else 1)
      by_cases h5 : g.SameCycle (Fin.last m) (Fin.castSucc k)
      · rw [if_pos h5, if_pos (Equiv.Perm.sameCycle_symm_apply_right.2 h5)]
      · rw [if_neg h5, if_neg (fun h6 => h5 (Equiv.Perm.sameCycle_symm_apply_right.1 h6))]
    calc ∑ j, Z (Fin.castSucc j) * (r K (Fin.castSucc j) k - r K (g (Fin.castSucc j)) k)
        = ∑ j, Z (Fin.castSucc j) * r K (id (Fin.castSucc j)) k
          - ∑ j, Z (Fin.castSucc j) * r K (g (Fin.castSucc j)) k := by
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro j _
          exact mul_sub _ _ _
      _ = 0 := by rw [h2, h3, h4, sub_self]

lemma adj_eq (hm : 1 ≤ m) (σ τ : Equiv.Perm (Fin (m + 1))) :
    OMA.S_mo_334899.adj (m + 1) K σ τ = (Q K σ).det⁻¹ *
      Matrix.det (Matrix.of (fun j : Fin m => r K (σ (Fin.castSucc j)) - r K (τ (Fin.castSucc j)))) := by
  rw [N_mul_Q, Matrix.det_mul, mul_comm (N K (σ⁻¹ * τ)).det, ← mul_assoc, inv_mul_cancel₀ (det_Q_ne_zero σ), one_mul]
  by_cases h : (σ⁻¹ * τ).IsCycle ∧ (σ⁻¹ * τ).support.card = m + 1
  · rw [det_N_one _ h.1 h.2]
    unfold OMA.S_mo_334899.adj
    rw [Matrix.of_apply, if_pos h]
  · rw [det_N_zero hm _ h]
    unfold OMA.S_mo_334899.adj
    rw [Matrix.of_apply, if_neg h]

theorem rank_eq (hm : 1 ≤ m) (h2 : (2 : K) ≠ 0) :
    (OMA.S_mo_334899.adj (m + 1) K).rank = Fintype.card (T m) := by
  classical
  let X : Matrix (Equiv.Perm (Fin (m + 1))) (T m) K := fun σ t =>
    (Q K σ).det⁻¹ * mix K t.1 (fun j => σ (Fin.castSucc j)) (ur K (b t.1 t.2))
  let Y : Matrix (T m) (Equiv.Perm (Fin (m + 1))) K := fun t τ =>
    eps K t.1 * (sg K (b t.1 t.2) * mix K t.1 (fun j => Fin.castSucc (b t.1 t.2 j)) (fun j => r K (τ (Fin.castSucc j))))
  have hA : OMA.S_mo_334899.adj (m + 1) K = X * Y := by
    ext σ τ
    rw [adj_eq hm, expand, Matrix.mul_apply, Finset.mul_sum, Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro J _
    rw [laplace J σ, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro I _
    change _ = ((Q K σ).det⁻¹ * mix K J (fun j => σ (Fin.castSucc j)) (ur K (b J I))) *
      (eps K J * (sg K (b J I) * mix K J (fun j => Fin.castSucc (b J I j)) (fun j => r K (τ (Fin.castSucc j)))))
    ring
  have hcard : ∀ t t' : T m, t.1 = t'.1 → t.2.1 = t'.2.1 → t = t' := by
    rintro ⟨J, I, hI⟩ ⟨J', I', hI'⟩ h1 h3
    change J = J' at h1
    change I = I' at h3
    subst h1
    subst h3
    rfl
  have hX : Function.Injective X.mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    funext t
    refine indep (K := K) (fun t : T m => t.1) (fun t : T m => b t.1 t.2) ?_ h2 c ?_ t
    · intro t t' h1 h3
      apply hcard t t' h1
      symm
      apply Finset.eq_of_subset_of_card_le
      · intro i hi
        exact (b_spec t.1 t.2 i).1 (h3 i ((b_spec t'.1 t'.2 i).2 hi))
      · have h1' : t.1 = t'.1 := h1
        exact le_of_eq (by rw [t.2.2, t'.2.2, h1'])
    · intro σ
      have h3 := congrFun hc σ
      change ∑ t, X σ t * c t = 0 at h3
      have h4 : ∑ t, X σ t * c t = (Q K σ).det⁻¹ *
          ∑ t : T m, c t * mix K t.1 (fun j => σ (Fin.castSucc j)) (ur K (b t.1 t.2)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro t _
        change (Q K σ).det⁻¹ * mix K t.1 (fun j => σ (Fin.castSucc j)) (ur K (b t.1 t.2)) * c t = _
        ring
      rw [h4] at h3
      rcases mul_eq_zero.1 h3 with h5 | h5
      · exact absurd h5 (inv_ne_zero (det_Q_ne_zero σ))
      · exact h5
  have hY : Function.Injective (Matrix.transpose Y).mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    funext t
    have h3 : ∀ t : T m, c t * (eps K t.1 * sg K (b t.1 t.2)) = 0 := by
      refine indep (K := K) (fun t : T m => (t.1)ᶜ) (fun t : T m => b t.1 t.2) ?_ h2
        (fun t => c t * (eps K t.1 * sg K (b t.1 t.2))) ?_
      · intro t t' h1 h3
        have h1' : t.1 = t'.1 := compl_injective h1
        apply hcard t t' h1'
        apply Finset.eq_of_subset_of_card_le
        · intro i hi
          by_contra hcon
          have h4 : (b t'.1 t'.2).symm i ∈ (t'.1)ᶜ := by
            rw [Finset.mem_compl, b_spec]
            exact hcon
          have h5 : (b t.1 t.2).symm i ∈ (t.1)ᶜ := h3 i h4
          rw [Finset.mem_compl, b_spec] at h5
          exact h5 hi
        · exact le_of_eq (by rw [t.2.2, t'.2.2, h1'])
      · intro τ
        have h3 := congrFun hc τ
        change ∑ t, Y t τ * c t = 0 at h3
        refine Eq.trans (Finset.sum_congr rfl ?_) h3
        intro t _
        have h4 : mix K t.1 (fun j => Fin.castSucc (b t.1 t.2 j)) (fun j => r K (τ (Fin.castSucc j))) =
            mix K (t.1)ᶜ (fun j => τ (Fin.castSucc j)) (ur K (b t.1 t.2)) := by
          unfold mix
          congr 2
          funext j
          by_cases hj : j ∈ t.1
          · rw [if_pos hj, if_neg (fun h => (Finset.mem_compl.1 h) hj), r_castSucc]
            rfl
          · rw [if_neg hj, if_pos (Finset.mem_compl.2 hj)]
        change c t * (eps K t.1 * sg K (b t.1 t.2)) *
            mix K (t.1)ᶜ (fun j => τ (Fin.castSucc j)) (ur K (b t.1 t.2)) =
          eps K t.1 * (sg K (b t.1 t.2) *
            mix K t.1 (fun j => Fin.castSucc (b t.1 t.2 j)) (fun j => r K (τ (Fin.castSucc j)))) * c t
        rw [h4]
        ring
    rcases mul_eq_zero.1 (h3 t) with h5 | h5
    · exact h5
    · exact absurd h5 (mul_ne_zero (eps_ne_zero _) (sg_ne_zero _))
  have hYr : Y.rank = Fintype.card (T m) := by
    rw [← Matrix.rank_transpose, Matrix.rank, LinearMap.finrank_range_of_inj hY, Module.finrank_fintype_fun_eq_card]
  have hYtop : LinearMap.range Y.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_fintype_fun_eq_card, ← hYr]
    rfl
  rw [hA, Matrix.rank, Matrix.mulVecLin_mul, LinearMap.range_comp, hYtop, ← LinearMap.range_eq_map,
    LinearMap.finrank_range_of_inj hX, Module.finrank_fintype_fun_eq_card]

end

end M2.p334899

theorem OMA.solution : type_of% @OMA.S_mo_334899.main := by
  intro n p hn hp hp2
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have : Fact p.Prime := ⟨hp⟩
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have h3 : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h3
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h3)
  exact (M2.p334899.rank_eq (K := ZMod p) (by omega) h2).trans
    (M2.p334899.rank_eq (K := ℚ) (by omega) two_ne_zero).symm
