import OMAStatements.S_oeis_a046160
import Mathlib.GroupTheory.Coxeter.Length
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Proof of OEIS A046160 (Martin Fuller's conjecture on Soddy's bowl)

Source: https://oeis.org/A046160 (Martin Fuller, 28 March 2026);
formalization by @speech115 in OMAStatements.S_oeis_a046160.
Background: Frederick Soddy's bowl of integers and H. Chen's formulation
of three-dimensional Apollonian sphere packings.

Proof overview:
1. Forward direction (necessity):
   - Modulo 3, every reflection preserves each bend coordinate modulo 3,
     giving `b % 3 = 0 ∨ b % 3 = 2`.
   - The five reflections `reflect · i` satisfy `r_i^2 = 1` and `(r_i r_j)^3 = 1`,
     hence define an action of the hyperbolic Coxeter group `W` with `M i j = 3` (`i ≠ j`)
     preserving the bilinear form `B x y = 3 * ∑ x_k y_k - (∑ x_k)(∑ y_k)`.
   - By strong induction on Coxeter length (using the rank-2 parabolic subgroups `S_3`),
     `ℓ (w * s i) > ℓ w` implies `w (f i)` has all coordinates `≥ 0` (positive root theorem).
   - Hence for `e m` (`-1` at `m`, `1` elsewhere), every element of `W · e m` is either `e m`
     itself or has all coordinates `≥ 1`.
   - Since `2 * bends = 4 * e 0 + e 1 + e 2` and `2 * weightedHeights = e 2 - e 1`,
     any off-plane sphere (`weightedHeights ≠ 0`) must have `0 < b` and `b ≠ 3`.

2. Reverse direction (sufficiency):
   - Fixing the outer sphere `(-1, 0)`, the four remaining reflections act on Eisenstein
     integer pairs `(u, v) ∈ ℤ[ω]^2` with `(b, b*z) = (N(u) + N(v) + 1, N(u) - N(v))`.
     Up to permutations fixing index `0` and global Eisenstein unit scaling, they generate
     all elementary row/column shears in `SL_2(ℤ[ω])`, hence every unimodular pair `(u, v)`
     is reachable.
   - Using the left- and right-Euclidean Eisenstein quaternion order `O = ℤ[ω] ⊕ ℤ[ω] j`,
     every `m ≥ 1` with `3 ∤ m` and `m ≠ 2` is the norm of a left-`ℤ[ω]`-unimodular
     quaternion `u + v j` with `N(u) ≠ N(v)`. Setting `m = b - 1` yields `occursOffPlane b`.
-/

namespace OMA.S_oeis_a046160

/-! ### Part 1: Forward direction via Coxeter positive roots -/

private lemma fin5_cases (k : Fin 5) : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by
  fin_cases k <;> decide

private lemma bends_mod_three_aux (w : List (Fin 5)) :
    ∀ k : Fin 5, columnAfter bends w k % 3 = bends k % 3 := by
  induction w with
  | nil => intro k; rfl
  | cons i w ih =>
    intro k
    have h0 := ih 0; have h1 := ih 1; have h2 := ih 2; have h3 := ih 3; have h4 := ih 4
    simp only [bends, Fin.isValue, Fin.reduceEq, ↓reduceIte, or_self, or_true, true_or,
      or_false, false_or] at h0 h1 h2 h3 h4
    simp only [columnAfter, reflect]
    rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl <;>
    rcases fin5_cases k with rfl | rfl | rfl | rfl | rfl <;>
      simp only [Function.update, bends, Fin.isValue, Fin.reduceEq, ↓reduceIte, ↓reduceDIte,
        or_self, or_true, true_or, or_false, false_or] <;>
      omega

private lemma bends_mod_three (w : List (Fin 5)) (i : Fin 5) :
    columnAfter bends w i % 3 = 0 ∨ columnAfter bends w i % 3 = 2 := by
  have h := bends_mod_three_aux w i
  rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl <;>
    simp only [bends, Fin.isValue, Fin.reduceEq, ↓reduceIte, or_self, or_true, true_or,
      or_false, false_or] at h <;>
    omega

private def coxM : CoxeterMatrix (Fin 5) where
  M i j := if i = j then 1 else 3
  isSymm := by ext i j; simp [Matrix.transpose, eq_comm]
  diagonal i := by simp
  off_diagonal i j h := by simp [h]

private abbrev W := coxM.Group
private noncomputable abbrev cs : CoxeterSystem coxM W := coxM.toCoxeterSystem

private lemma reflect_reflect (c : Column) (i : Fin 5) : reflect (reflect c i) i = c := by
  ext k
  fin_cases i <;> fin_cases k <;> simp [reflect, Function.update] <;> ring

private def reflectEquiv (i : Fin 5) : Equiv.Perm Column where
  toFun c := reflect c i
  invFun c := reflect c i
  left_inv c := reflect_reflect c i
  right_inv c := reflect_reflect c i

private def B (x y : Column) : ℤ :=
  3 * (x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3 + x 4 * y 4) -
  (x 0 + x 1 + x 2 + x 3 + x 4) * (y 0 + y 1 + y 2 + y 3 + y 4)

private def rootVec (i : Fin 5) : Column := fun k => if k = i then 1 else 0

private lemma reflect_eq_sub_B (x : Column) (i k : Fin 5) :
    reflect x i k = x k - if k = i then B x (rootVec i) else 0 := by
  fin_cases i <;> fin_cases k <;> simp [reflect, Function.update, B, rootVec] <;> ring

private lemma B_reflect_root_self (x : Column) (a : Fin 5) :
    B (reflect x a) (rootVec a) = -B x (rootVec a) := by
  fin_cases a <;> simp [B, reflect, Function.update, rootVec] <;> ring

private lemma B_reflect_root_ne (x : Column) (a b : Fin 5) (hab : a ≠ b) :
    B (reflect x a) (rootVec b) = B x (rootVec b) + B x (rootVec a) := by
  fin_cases a <;> fin_cases b <;> try exact absurd rfl hab
  all_goals simp [B, reflect, Function.update, rootVec] <;> ring

private lemma reflect_braid_symm (x : Column) (a b : Fin 5) (hab : a ≠ b) :
    reflect (reflect (reflect x a) b) a = reflect (reflect (reflect x b) a) b := by
  ext k
  rw [reflect_eq_sub_B, reflect_eq_sub_B, reflect_eq_sub_B,
      reflect_eq_sub_B, reflect_eq_sub_B, reflect_eq_sub_B]
  rw [B_reflect_root_ne (reflect x a) b a (Ne.symm hab),
      B_reflect_root_self x a,
      B_reflect_root_ne x a b hab,
      B_reflect_root_ne (reflect x b) a b hab,
      B_reflect_root_self x b,
      B_reflect_root_ne x b a (Ne.symm hab)]
  by_cases hka : k = a <;> by_cases hkb : k = b <;> simp [hka, hkb, hab, hab.symm] <;> ring

private lemma reflect_braid_step (c : Column) (i j : Fin 5) (hij : i ≠ j) :
    reflect (reflect (reflect (reflect (reflect (reflect c j) i) j) i) j) i = c := by
  rw [reflect_braid_symm c j i (Ne.symm hij), reflect_reflect, reflect_reflect, reflect_reflect]

private lemma reflectEquiv_liftable : coxM.IsLiftable reflectEquiv := by
  intro i j
  change (reflectEquiv i * reflectEquiv j) ^ (if i = j then 1 else 3) = 1
  by_cases hij : i = j
  · subst hij
    ext c k
    simp [reflectEquiv, reflect_reflect]
  · simp only [hij, ↓reduceIte]
    have hpow : (reflectEquiv i * reflectEquiv j) ^ 3 =
        reflectEquiv i * reflectEquiv j * (reflectEquiv i * reflectEquiv j) *
          (reflectEquiv i * reflectEquiv j) := by
      simp [pow_succ, mul_assoc]
    rw [hpow]
    ext c k
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply, reflectEquiv, Equiv.coe_fn_mk]
    exact congrFun (reflect_braid_step c i j hij) k

private noncomputable def actHom : W →* Equiv.Perm Column :=
  cs.lift ⟨reflectEquiv, reflectEquiv_liftable⟩

private lemma actHom_simple (i : Fin 5) (c : Column) :
    actHom (cs.simple i) c = reflect c i := by
  have h : actHom (cs.simple i) = reflectEquiv i :=
    cs.lift_apply_simple reflectEquiv_liftable i
  rw [h]; rfl

private lemma columnAfter_eq_act (c : Column) (w : List (Fin 5)) :
    columnAfter c w = actHom (cs.wordProd w) c := by
  induction w with
  | nil => simp [columnAfter]
  | cons i w ih =>
    rw [columnAfter, ih, cs.wordProd_cons, map_mul, Equiv.Perm.mul_apply, actHom_simple]

private lemma reflect_add (x y : Column) (i : Fin 5) :
    reflect (fun k => x k + y k) i = fun k => reflect x i k + reflect y i k := by
  ext k; fin_cases i <;> fin_cases k <;> simp [reflect, Function.update] <;> ring

private lemma reflect_smul (a : ℤ) (x : Column) (i : Fin 5) :
    reflect (fun k => a * x k) i = fun k => a * reflect x i k := by
  ext k; fin_cases i <;> fin_cases k <;> simp [reflect, Function.update] <;> ring

private lemma act_add (g : W) (x y : Column) :
    actHom g (fun k => x k + y k) = fun k => actHom g x k + actHom g y k := by
  induction g using cs.simple_induction_left with
  | one => rfl
  | mul_simple_left i g ih =>
    simp only [map_mul, Equiv.Perm.mul_apply, actHom_simple, ih, reflect_add]

private lemma act_smul (g : W) (a : ℤ) (x : Column) :
    actHom g (fun k => a * x k) = fun k => a * actHom g x k := by
  induction g using cs.simple_induction_left with
  | one => rfl
  | mul_simple_left i g ih =>
    simp only [map_mul, Equiv.Perm.mul_apply, actHom_simple, ih, reflect_smul]

private lemma B_reflect (x y : Column) (i : Fin 5) :
    B (reflect x i) (reflect y i) = B x y := by
  fin_cases i <;> simp [B, reflect, Function.update] <;> ring

private lemma B_act (g : W) (x y : Column) :
    B (actHom g x) (actHom g y) = B x y := by
  induction g using cs.simple_induction_left with
  | one => rfl
  | mul_simple_left i g ih =>
    simp only [map_mul, Equiv.Perm.mul_apply, actHom_simple, B_reflect, ih]

private lemma reflect_root_ne (i j : Fin 5) (hij : i ≠ j) :
    reflect (rootVec i) j = fun k => rootVec i k + rootVec j k := by
  ext k
  fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
  all_goals fin_cases k <;> simp [reflect, Function.update, rootVec]

private lemma reflect_root_braid (i j : Fin 5) (hij : i ≠ j) :
    reflect (reflect (rootVec i) j) i = rootVec j := by
  ext k
  fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
  all_goals fin_cases k <;> simp [reflect, Function.update, rootVec]

private lemma braid_eq (i j : Fin 5) (hij : i ≠ j) :
    cs.simple i * cs.simple j * cs.simple i = cs.simple j * cs.simple i * cs.simple j := by
  have h3 : (cs.simple i * cs.simple j) ^ 3 = 1 := by
    have h := cs.simple_mul_simple_pow i j
    simpa [coxM, hij] using h
  have h3' : cs.simple i * cs.simple j * cs.simple i * cs.simple j * cs.simple i * cs.simple j = 1 := by
    simpa [pow_succ, mul_assoc] using h3
  have hi : cs.simple i * cs.simple i = 1 := cs.simple_mul_simple_self i
  have hj : cs.simple j * cs.simple j = 1 := cs.simple_mul_simple_self j
  calc
    cs.simple i * cs.simple j * cs.simple i
        = (cs.simple i * cs.simple j * cs.simple i * cs.simple j * cs.simple i * cs.simple j) *
            (cs.simple j * cs.simple i * cs.simple j) := by
          simp only [mul_assoc]
          rw [← mul_assoc (cs.simple j) (cs.simple j), hj, one_mul]
          rw [← mul_assoc (cs.simple i) (cs.simple i), hi, one_mul]
          rw [hj, mul_one]
    _ = cs.simple j * cs.simple i * cs.simple j := by rw [h3', one_mul]

private lemma pos_root_aux (n : ℕ) :
    ∀ (w : W), cs.length w = n → ∀ (i : Fin 5),
      cs.length w < cs.length (w * cs.simple i) → ∀ k : Fin 5, 0 ≤ actHom w (rootVec i) k := by
  classical
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro w hw i hi
    by_cases h0 : n = 0
    · subst h0
      have hw1 : w = 1 := cs.length_eq_zero_iff.mp hw
      subst hw1
      intro k; simp [rootVec]; split_ifs <;> omega
    · have hwne : w ≠ 1 := by
        intro h1; subst h1; simp at hw; exact h0 hw.symm
      obtain ⟨j, hj⟩ := cs.exists_rightDescent_of_ne_one hwne
      have hjlt : cs.length (w * cs.simple j) < cs.length w := by
        have := cs.isRightDescent_iff.mp hj; omega
      have hij : i ≠ j := by
        intro heq; subst heq; omega
      have hbraid := braid_eq i j hij
      have hsi : cs.simple i * cs.simple i = 1 := cs.simple_mul_simple_self i
      have hsj : cs.simple j * cs.simple j = 1 := cs.simple_mul_simple_self j
      let S : Finset W :=
        {w, w * cs.simple i, w * cs.simple j,
         w * cs.simple i * cs.simple j, w * cs.simple j * cs.simple i,
         w * cs.simple i * cs.simple j * cs.simple i}
      have hSne : S.Nonempty := ⟨w, by simp [S]⟩
      obtain ⟨u, huS, humin⟩ := S.exists_min_image cs.length hSne
      have hmem_si : ∀ x ∈ S, x * cs.simple i ∈ S := by
        intro x hx
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · left; rw [mul_assoc, hsi, mul_one]
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
        · exact Or.inr (Or.inr (Or.inl (by rw [mul_assoc, hsi, mul_one])))
        · exact Or.inr (Or.inr (Or.inr (Or.inl (by rw [mul_assoc, hsi, mul_one]))))
      have hmem_sj : ∀ x ∈ S, x * cs.simple j ∈ S := by
        intro x hx
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · left; rw [mul_assoc, hsj, mul_one]
        · exact Or.inr (Or.inl (by rw [mul_assoc, hsj, mul_one]))
        · right; right; right; right; right
          calc
            w * cs.simple j * cs.simple i * cs.simple j
                = w * (cs.simple j * cs.simple i * cs.simple j) := by simp only [mul_assoc]
            _ = w * (cs.simple i * cs.simple j * cs.simple i) := by rw [← hbraid]
            _ = w * cs.simple i * cs.simple j * cs.simple i := by simp only [mul_assoc]
        · right; right; right; right; left
          calc
            w * cs.simple i * cs.simple j * cs.simple i * cs.simple j
                = w * (cs.simple i * cs.simple j * cs.simple i) * cs.simple j := by
                  simp only [mul_assoc]
            _ = w * (cs.simple j * cs.simple i * cs.simple j) * cs.simple j := by rw [hbraid]
            _ = w * cs.simple j * cs.simple i * (cs.simple j * cs.simple j) := by
                  simp only [mul_assoc]
            _ = w * cs.simple j * cs.simple i := by rw [hsj, mul_one]
      have hmin_pos : ∀ x ∈ S, cs.length x = cs.length u →
          (∀ k, 0 ≤ actHom x (rootVec i) k) ∧ (∀ k, 0 ≤ actHom x (rootVec j) k) := by
        intro x hx hlen
        have hxlt : cs.length x < n := by
          have h1 : cs.length u ≤ cs.length (w * cs.simple j) :=
            humin _ (by simp [S])
          omega
        have hxi : cs.length x < cs.length (x * cs.simple i) := by
          have hle : cs.length u ≤ cs.length (x * cs.simple i) := humin _ (hmem_si x hx)
          have hne : cs.length (x * cs.simple i) ≠ cs.length x := cs.length_mul_simple_ne x i
          omega
        have hxj : cs.length x < cs.length (x * cs.simple j) := by
          have hle : cs.length u ≤ cs.length (x * cs.simple j) := humin _ (hmem_sj x hx)
          have hne : cs.length (x * cs.simple j) ≠ cs.length x := cs.length_mul_simple_ne x j
          omega
        exact ⟨ih _ hxlt x rfl i hxi, ih _ hxlt x rfl j hxj⟩
      have hult : cs.length u < cs.length w :=
        lt_of_le_of_lt (humin _ (by simp [S])) hjlt
      obtain ⟨hui, huj⟩ := hmin_pos u huS rfl
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at huS
      rcases huS with hu | hu | hu | hu | hu | hu
      · subst hu; omega
      · rw [← hu] at hi; omega
      · have hw_eq : w = u * cs.simple j := by rw [hu, mul_assoc, hsj, mul_one]
        intro k
        rw [hw_eq, map_mul, Equiv.Perm.mul_apply, actHom_simple, reflect_root_ne i j hij, act_add]
        dsimp only
        have := hui k; have := huj k; omega
      · have hwsi : w * cs.simple i = u * cs.simple j := by
          rw [hu, mul_assoc (w * cs.simple i), hsj, mul_one]
        have hlen_uj : cs.length (u * cs.simple j) ≤ cs.length u + 1 := by
          have := cs.length_mul_le u (cs.simple j); rw [cs.length_simple] at this; exact this
        rw [hwsi] at hi
        omega
      · have hw_eq : w = u * cs.simple i * cs.simple j := by
          rw [hu, mul_assoc (w * cs.simple j), hsi, mul_one, mul_assoc, hsj, mul_one]
        intro k
        rw [hw_eq, map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
          actHom_simple, actHom_simple, reflect_root_braid i j hij]
        exact huj k
      · have hwsi : w * cs.simple i = u * cs.simple i * cs.simple j := by
          rw [hu]
          calc
            w * cs.simple i
                = w * cs.simple i * (cs.simple j * cs.simple j) := by rw [hsj, mul_one]
            _ = w * cs.simple i * cs.simple j * (cs.simple i * cs.simple i) * cs.simple j := by
                  simp only [mul_assoc, hsi, mul_one]
            _ = w * cs.simple i * cs.simple j * cs.simple i * cs.simple i * cs.simple j := by
                  simp only [mul_assoc]
        have hlen_wsi : cs.length (w * cs.simple i) ≤ cs.length u + 2 := by
          rw [hwsi]
          have h1 := cs.length_mul_le (u * cs.simple i) (cs.simple j)
          have h2 := cs.length_mul_le u (cs.simple i)
          simp only [cs.length_simple] at h1 h2
          omega
        have hlen_w : cs.length w = cs.length u + 1 := by omega
        have hu'_mem : w * cs.simple j ∈ S := by simp [S]
        have hu'_len : cs.length (w * cs.simple j) = cs.length u := by
          have hle := humin _ hu'_mem
          omega
        obtain ⟨hu'i, hu'j⟩ := hmin_pos (w * cs.simple j) hu'_mem hu'_len
        have hw_eq : w = (w * cs.simple j) * cs.simple j := by rw [mul_assoc, hsj, mul_one]
        intro k
        rw [hw_eq, map_mul, Equiv.Perm.mul_apply, actHom_simple, reflect_root_ne i j hij, act_add]
        dsimp only
        have := hu'i k; have := hu'j k; omega

private lemma pos_root (w : W) (i : Fin 5) (h : cs.length w < cs.length (w * cs.simple i))
    (k : Fin 5) : 0 ≤ actHom w (rootVec i) k :=
  pos_root_aux (cs.length w) w rfl i h k

private def fundVec (m : Fin 5) : Column := fun k => if k = m then -1 else 1

private lemma B_fundVec (m : Fin 5) (y : Column) : B (fundVec m) y = -6 * y m := by
  fin_cases m <;> simp [B, fundVec] <;> ring

private lemma fundVec_orbit_aux (n : ℕ) :
    ∀ (g : W), cs.length g = n → ∀ (m : Fin 5),
      actHom g (fundVec m) = fundVec m ∨ ∀ k : Fin 5, 1 ≤ actHom g (fundVec m) k := by
  induction n with
  | zero =>
    intro g hg m
    have hg1 : g = 1 := cs.length_eq_zero_iff.mp hg
    subst hg1
    left; rfl
  | succ n ih =>
    intro g hg m
    have hgne : g ≠ 1 := by
      intro h1; subst h1; simp at hg
    obtain ⟨i, hi⟩ := cs.exists_leftDescent_of_ne_one hgne
    have hilt : cs.length (cs.simple i * g) < cs.length g := by
      have := cs.isLeftDescent_iff.mp hi; omega
    have hstep : cs.length (cs.simple i * g) = n := by
      have h := cs.length_simple_mul g i
      omega
    let g' := cs.simple i * g
    have hg_eq : g = cs.simple i * g' := by
      simp only [g', ← mul_assoc, cs.simple_mul_simple_self, one_mul]
    have hgt : cs.length g'⁻¹ < cs.length (g'⁻¹ * cs.simple i) := by
      have h1 : cs.length g'⁻¹ = n := by rw [cs.length_inv]; exact hstep
      have h2 : g'⁻¹ * cs.simple i = g⁻¹ := by
        simp only [g', mul_inv_rev, cs.inv_simple, mul_assoc, cs.simple_mul_simple_self, mul_one]
      rw [h1, h2, cs.length_inv, hg]
      omega
    have hc_nonneg : 0 ≤ actHom g'⁻¹ (rootVec i) m := pos_root g'⁻¹ i hgt m
    have hB : B (actHom g' (fundVec m)) (rootVec i) = -6 * actHom g'⁻¹ (rootVec i) m := by
      have hinv : B (actHom g' (fundVec m)) (rootVec i) =
          B (actHom g'⁻¹ (actHom g' (fundVec m))) (actHom g'⁻¹ (rootVec i)) :=
        (B_act g'⁻¹ _ _).symm
      rw [hinv, ← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one,
        Equiv.Perm.one_apply, B_fundVec]
    have hcoord : ∀ k : Fin 5,
        actHom g (fundVec m) k =
          actHom g' (fundVec m) k +
            if k = i then 6 * actHom g'⁻¹ (rootVec i) m else 0 := by
      intro k
      rw [hg_eq, map_mul, Equiv.Perm.mul_apply, actHom_simple, reflect_eq_sub_B, hB]
      split_ifs <;> ring
    rcases ih g' hstep m with hfix | hpos
    · by_cases him : i = m
      · subst him
        right
        have hBi : B (fundVec i) (rootVec i) = -6 := by
          rw [B_fundVec]; simp [rootVec]
        rw [hfix] at hB
        have hc1 : actHom g'⁻¹ (rootVec i) i = 1 := by omega
        intro k
        rw [hcoord k, hfix, hc1]
        simp only [fundVec]
        split_ifs <;> omega
      · left
        have hBi : B (fundVec m) (rootVec i) = 0 := by
          rw [B_fundVec]; simp [rootVec, Ne.symm him]
        rw [hfix] at hB
        have hc0 : actHom g'⁻¹ (rootVec i) m = 0 := by omega
        ext k
        rw [hcoord k, hfix, hc0]
        simp
    · right
      intro k
      rw [hcoord k]
      have hk := hpos k
      split_ifs <;> omega

private lemma fundVec_orbit (g : W) (m : Fin 5) :
    actHom g (fundVec m) = fundVec m ∨ ∀ k : Fin 5, 1 ≤ actHom g (fundVec m) k :=
  fundVec_orbit_aux (cs.length g) g rfl m

private lemma bends_linear (g : W) (i : Fin 5) :
    2 * actHom g bends i =
      4 * actHom g (fundVec 0) i + actHom g (fundVec 1) i + actHom g (fundVec 2) i := by
  have h0 : (fun k => 2 * bends k) =
      fun k => (4 * fundVec 0 k + fundVec 1 k) + fundVec 2 k := by
    ext k; fin_cases k <;> simp [bends, fundVec]
  have h1 := congrFun (congrArg (actHom g) h0) i
  simp only [act_smul, act_add] at h1
  exact h1

private lemma heights_linear (g : W) (i : Fin 5) :
    2 * actHom g weightedHeights i =
      actHom g (fundVec 2) i - actHom g (fundVec 1) i := by
  have h0 : (fun k => 2 * weightedHeights k + fundVec 1 k) = fundVec 2 := by
    ext k; fin_cases k <;> simp [weightedHeights, fundVec]
  have h1 := congrFun (congrArg (actHom g) h0) i
  simp only [act_add, act_smul] at h1
  omega

private lemma fix_fundVec_other (g : W) (m n : Fin 5) (hmn : m ≠ n)
    (hfix : actHom g (fundVec m) = fundVec m) :
    actHom g (fundVec n) m = 1 := by
  have h1 : B (actHom g (fundVec m)) (actHom g (fundVec n)) = B (fundVec m) (fundVec n) :=
    B_act g (fundVec m) (fundVec n)
  rw [hfix, B_fundVec, B_fundVec] at h1
  simp only [fundVec, hmn, ↓reduceIte] at h1
  omega

private lemma forward_dir (b : ℤ) (h : occursOffPlane b) :
    0 < b ∧ b ≠ 3 ∧ (b % 3 = 0 ∨ b % 3 = 2) := by
  rcases h with ⟨w, i, hb, hz⟩
  refine ⟨?_, ?_, ?_⟩
  · -- 0 < b
    rw [columnAfter_eq_act] at hb hz
    set g := cs.wordProd w
    have hbl := bends_linear g i
    have hzl := heights_linear g i
    rcases fundVec_orbit g 0 with h0 | h0
    · by_cases hi0 : i = 0
      · subst hi0
        have h1 := fix_fundVec_other g 0 1 (by decide) h0
        have h2 := fix_fundVec_other g 0 2 (by decide) h0
        omega
      · have hd0 : actHom g (fundVec 0) i = 1 := by rw [h0]; simp [fundVec, hi0]
        rcases fundVec_orbit g 1 with h1 | h1
        · by_cases hi1 : i = 1
          · subst hi1
            have hd2 := fix_fundVec_other g 1 2 (by decide) h1
            have hd1 : actHom g (fundVec 1) 1 = -1 := by rw [h1]; simp [fundVec]
            omega
          · have hd1 : actHom g (fundVec 1) i = 1 := by rw [h1]; simp [fundVec, hi1]
            rcases fundVec_orbit g 2 with h2 | h2
            · have hd2 : -1 ≤ actHom g (fundVec 2) i := by rw [h2]; simp [fundVec]; split_ifs <;> omega
              omega
            · have hd2 := h2 i; omega
        · have hd1 := h1 i
          rcases fundVec_orbit g 2 with h2 | h2
          · have hd2 : -1 ≤ actHom g (fundVec 2) i := by rw [h2]; simp [fundVec]; split_ifs <;> omega
            omega
          · have hd2 := h2 i; omega
    · have hd0 := h0 i
      rcases fundVec_orbit g 1 with h1 | h1
      · have hd1 : -1 ≤ actHom g (fundVec 1) i := by rw [h1]; simp [fundVec]; split_ifs <;> omega
        rcases fundVec_orbit g 2 with h2 | h2
        · have hd2 : -1 ≤ actHom g (fundVec 2) i := by rw [h2]; simp [fundVec]; split_ifs <;> omega
          omega
        · have hd2 := h2 i; omega
      · have hd1 := h1 i
        rcases fundVec_orbit g 2 with h2 | h2
        · have hd2 : -1 ≤ actHom g (fundVec 2) i := by rw [h2]; simp [fundVec]; split_ifs <;> omega
          omega
        · have hd2 := h2 i; omega
  · -- b ≠ 3
    rw [columnAfter_eq_act] at hb hz
    set g := cs.wordProd w
    have hbl := bends_linear g i
    have hzl := heights_linear g i
    rcases fundVec_orbit g 0 with h0 | h0
    · by_cases hi0 : i = 0
      · subst hi0
        have h1 := fix_fundVec_other g 0 1 (by decide) h0
        have h2 := fix_fundVec_other g 0 2 (by decide) h0
        omega
      · have hd0 : actHom g (fundVec 0) i = 1 := by rw [h0]; simp [fundVec, hi0]
        rcases fundVec_orbit g 1 with h1 | h1
        · by_cases hi1 : i = 1
          · subst hi1
            have hd2 := fix_fundVec_other g 1 2 (by decide) h1
            have hd1 : actHom g (fundVec 1) 1 = -1 := by rw [h1]; simp [fundVec]
            omega
          · have hd1 : actHom g (fundVec 1) i = 1 := by rw [h1]; simp [fundVec, hi1]
            rcases fundVec_orbit g 2 with h2 | h2
            · by_cases hi2 : i = 2
              · subst hi2
                have hd2 : actHom g (fundVec 2) 2 = -1 := by rw [h2]; simp [fundVec]
                omega
              · have hd2 : actHom g (fundVec 2) i = 1 := by rw [h2]; simp [fundVec, hi2]
                omega
            · have hd2 := h2 i; omega
        · have hd1 := h1 i
          rcases fundVec_orbit g 2 with h2 | h2
          · by_cases hi2 : i = 2
            · subst hi2
              have h1' := fix_fundVec_other g 2 1 (by decide) h2
              have hd2 : actHom g (fundVec 2) 2 = -1 := by rw [h2]; simp [fundVec]
              omega
            · have hd2 : actHom g (fundVec 2) i = 1 := by rw [h2]; simp [fundVec, hi2]
              omega
          · have hd2 := h2 i; omega
    · have hd0 := h0 i
      rcases fundVec_orbit g 1 with h1 | h1
      · by_cases hi1 : i = 1
        · subst hi1
          have h0' := fix_fundVec_other g 1 0 (by decide) h1
          have h2' := fix_fundVec_other g 1 2 (by decide) h1
          have hd1 : actHom g (fundVec 1) 1 = -1 := by rw [h1]; simp [fundVec]
          omega
        · have hd1 : actHom g (fundVec 1) i = 1 := by rw [h1]; simp [fundVec, hi1]
          rcases fundVec_orbit g 2 with h2 | h2
          · by_cases hi2 : i = 2
            · subst hi2
              have h0' := fix_fundVec_other g 2 0 (by decide) h2
              have h1' := fix_fundVec_other g 2 1 (by decide) h2
              have hd2 : actHom g (fundVec 2) 2 = -1 := by rw [h2]; simp [fundVec]
              omega
            · have hd2 : actHom g (fundVec 2) i = 1 := by rw [h2]; simp [fundVec, hi2]
              omega
          · have hd2 := h2 i; omega
      · have hd1 := h1 i
        rcases fundVec_orbit g 2 with h2 | h2
        · by_cases hi2 : i = 2
          · subst hi2
            have h0' := fix_fundVec_other g 2 0 (by decide) h2
            have h1' := fix_fundVec_other g 2 1 (by decide) h2
            have hd2 : actHom g (fundVec 2) 2 = -1 := by rw [h2]; simp [fundVec]
            omega
          · have hd2 : actHom g (fundVec 2) i = 1 := by rw [h2]; simp [fundVec, hi2]
            omega
        · have hd2 := h2 i; omega
  · rw [← hb]; exact bends_mod_three w i

/-! ### Part 2: Eisenstein integers and SL_2(ℤ[ω]) reachability -/

private structure Eis where
  a : ℤ
  b : ℤ
  deriving DecidableEq

namespace Eis

private lemma ext {x y : Eis} (ha : x.a = y.a) (hb : x.b = y.b) : x = y := by
  cases x; cases y; congr

private def zero : Eis := ⟨0, 0⟩
private def one : Eis := ⟨1, 0⟩
private def omega : Eis := ⟨0, 1⟩
private def omegaBar : Eis := ⟨1, -1⟩
private def ofInt (n : ℤ) : Eis := ⟨n, 0⟩
private def add (x y : Eis) : Eis := ⟨x.a + y.a, x.b + y.b⟩
private def neg (x : Eis) : Eis := ⟨-x.a, -x.b⟩
private def sub (x y : Eis) : Eis := ⟨x.a - y.a, x.b - y.b⟩
private def mul (x y : Eis) : Eis :=
  ⟨x.a * y.a - x.b * y.b, x.a * y.b + x.b * y.a + x.b * y.b⟩
private def conj (x : Eis) : Eis := ⟨x.a + x.b, -x.b⟩
private def norm (x : Eis) : ℤ := x.a * x.a + x.a * x.b + x.b * x.b
private def trace (x : Eis) : ℤ := 2 * x.a + x.b

private instance : CommRing Eis where
  add := add
  add_assoc := fun ⟨a1, b1⟩ ⟨a2, b2⟩ ⟨a3, b3⟩ =>
    congrArg₂ Eis.mk (by change (a1 + a2) + a3 = a1 + (a2 + a3); ring)
      (by change (b1 + b2) + b3 = b1 + (b2 + b3); ring)
  zero := zero
  zero_add := fun ⟨a1, b1⟩ =>
    congrArg₂ Eis.mk (by change 0 + a1 = a1; ring) (by change 0 + b1 = b1; ring)
  add_zero := fun ⟨a1, b1⟩ =>
    congrArg₂ Eis.mk (by change a1 + 0 = a1; ring) (by change b1 + 0 = b1; ring)
  nsmul n x := ⟨(n : ℤ) * x.a, (n : ℤ) * x.b⟩
  nsmul_zero := fun ⟨a1, b1⟩ =>
    congrArg₂ Eis.mk (by change ((0 : ℕ) : ℤ) * a1 = 0; simp)
      (by change ((0 : ℕ) : ℤ) * b1 = 0; simp)
  nsmul_succ := fun n ⟨a1, b1⟩ =>
    congrArg₂ Eis.mk (by change ((n + 1 : ℕ) : ℤ) * a1 = (n : ℤ) * a1 + a1; push_cast; ring)
      (by change ((n + 1 : ℕ) : ℤ) * b1 = (n : ℤ) * b1 + b1; push_cast; ring)
  add_comm := fun ⟨a1, b1⟩ ⟨a2, b2⟩ =>
    congrArg₂ Eis.mk (by change a1 + a2 = a2 + a1; ring)
      (by change b1 + b2 = b2 + b1; ring)
  neg := neg
  sub := sub
  sub_eq_add_neg := fun ⟨a1, b1⟩ ⟨a2, b2⟩ =>
    congrArg₂ Eis.mk (by change a1 - a2 = a1 + -a2; ring)
      (by change b1 - b2 = b1 + -b2; ring)
  zsmul n x := ⟨n * x.a, n * x.b⟩
  zsmul_zero' := fun ⟨a1, b1⟩ =>
    congrArg₂ Eis.mk (by change (0 : ℤ) * a1 = 0; ring) (by change (0 : ℤ) * b1 = 0; ring)
  zsmul_succ' := fun n ⟨a1, b1⟩ =>
    congrArg₂ Eis.mk (by change ((n.succ : ℕ) : ℤ) * a1 = (n : ℤ) * a1 + a1; push_cast; ring)
      (by change ((n.succ : ℕ) : ℤ) * b1 = (n : ℤ) * b1 + b1; push_cast; ring)
  zsmul_neg' := fun n ⟨a1, b1⟩ =>
    congrArg₂ Eis.mk
      (by change Int.negSucc n * a1 = -(((n.succ : ℕ) : ℤ) * a1); rw [Int.negSucc_eq]; push_cast; ring)
      (by change Int.negSucc n * b1 = -(((n.succ : ℕ) : ℤ) * b1); rw [Int.negSucc_eq]; push_cast; ring)
  neg_add_cancel := fun ⟨a1, b1⟩ =>
    congrArg₂ Eis.mk (by change -a1 + a1 = 0; ring) (by change -b1 + b1 = 0; ring)
  mul := mul
  mul_assoc := fun ⟨a1, b1⟩ ⟨a2, b2⟩ ⟨a3, b3⟩ =>
    congrArg₂ Eis.mk
      (by change (a1 * a2 - b1 * b2) * a3 - (a1 * b2 + b1 * a2 + b1 * b2) * b3 =
            a1 * (a2 * a3 - b2 * b3) - b1 * (a2 * b3 + b2 * a3 + b2 * b3); ring)
      (by change (a1 * a2 - b1 * b2) * b3 + (a1 * b2 + b1 * a2 + b1 * b2) * a3 +
            (a1 * b2 + b1 * a2 + b1 * b2) * b3 =
            a1 * (a2 * b3 + b2 * a3 + b2 * b3) + b1 * (a2 * a3 - b2 * b3) +
            b1 * (a2 * b3 + b2 * a3 + b2 * b3); ring)
  one := one
  one_mul := fun ⟨a1, b1⟩ =>
    congrArg₂ Eis.mk (by change 1 * a1 - 0 * b1 = a1; ring)
      (by change 1 * b1 + 0 * a1 + 0 * b1 = b1; ring)
  mul_one := fun ⟨a1, b1⟩ =>
    congrArg₂ Eis.mk (by change a1 * 1 - b1 * 0 = a1; ring)
      (by change a1 * 0 + b1 * 1 + b1 * 0 = b1; ring)
  left_distrib := fun ⟨a1, b1⟩ ⟨a2, b2⟩ ⟨a3, b3⟩ =>
    congrArg₂ Eis.mk
      (by change a1 * (a2 + a3) - b1 * (b2 + b3) = (a1 * a2 - b1 * b2) + (a1 * a3 - b1 * b3); ring)
      (by change a1 * (b2 + b3) + b1 * (a2 + a3) + b1 * (b2 + b3) =
            (a1 * b2 + b1 * a2 + b1 * b2) + (a1 * b3 + b1 * a3 + b1 * b3); ring)
  right_distrib := fun ⟨a1, b1⟩ ⟨a2, b2⟩ ⟨a3, b3⟩ =>
    congrArg₂ Eis.mk
      (by change (a1 + a2) * a3 - (b1 + b2) * b3 = (a1 * a3 - b1 * b3) + (a2 * a3 - b2 * b3); ring)
      (by change (a1 + a2) * b3 + (b1 + b2) * a3 + (b1 + b2) * b3 =
            (a1 * b3 + b1 * a3 + b1 * b3) + (a2 * b3 + b2 * a3 + b2 * b3); ring)
  zero_mul := fun ⟨a1, b1⟩ =>
    congrArg₂ Eis.mk (by change 0 * a1 - 0 * b1 = 0; ring)
      (by change 0 * b1 + 0 * a1 + 0 * b1 = 0; ring)
  mul_zero := fun ⟨a1, b1⟩ =>
    congrArg₂ Eis.mk (by change a1 * 0 - b1 * 0 = 0; ring)
      (by change a1 * 0 + b1 * 0 + b1 * 0 = 0; ring)
  mul_comm := fun ⟨a1, b1⟩ ⟨a2, b2⟩ =>
    congrArg₂ Eis.mk (by change a1 * a2 - b1 * b2 = a2 * a1 - b2 * b1; ring)
      (by change a1 * b2 + b1 * a2 + b1 * b2 = a2 * b1 + b2 * a1 + b2 * b1; ring)
  natCast n := ⟨n, 0⟩
  natCast_zero := rfl
  natCast_succ n :=
    congrArg₂ Eis.mk (by change ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1; push_cast; ring)
      (by change (0 : ℤ) = 0 + 0; ring)
  intCast n := ⟨n, 0⟩
  intCast_ofNat n := rfl
  intCast_negSucc n :=
    congrArg₂ Eis.mk
      (by change Int.negSucc n = -((n + 1 : ℕ) : ℤ); rw [Int.negSucc_eq]; push_cast; ring)
      (by change (0 : ℤ) = -0; ring)

@[simp] private lemma conj_zero : (0 : Eis).conj = 0 := rfl
@[simp] private lemma conj_one : (1 : Eis).conj = 1 := rfl

@[simp] private lemma zero_a : (0 : Eis).a = 0 := rfl
@[simp] private lemma zero_b : (0 : Eis).b = 0 := rfl
@[simp] private lemma one_a : (1 : Eis).a = 1 := rfl
@[simp] private lemma one_b : (1 : Eis).b = 0 := rfl
@[simp] private lemma add_a (x y : Eis) : (x + y).a = x.a + y.a := rfl
@[simp] private lemma add_b (x y : Eis) : (x + y).b = x.b + y.b := rfl
@[simp] private lemma neg_a (x : Eis) : (-x).a = -x.a := rfl
@[simp] private lemma neg_b (x : Eis) : (-x).b = -x.b := rfl
@[simp] private lemma sub_a (x y : Eis) : (x - y).a = x.a - y.a := rfl
@[simp] private lemma sub_b (x y : Eis) : (x - y).b = x.b - y.b := rfl
@[simp] private lemma mul_a (x y : Eis) : (x * y).a = x.a * y.a - x.b * y.b := rfl
@[simp] private lemma mul_b (x y : Eis) : (x * y).b = x.a * y.b + x.b * y.a + x.b * y.b := rfl
@[simp] private lemma conj_a (x : Eis) : x.conj.a = x.a + x.b := rfl
@[simp] private lemma conj_b (x : Eis) : x.conj.b = -x.b := rfl
@[simp] private lemma ofInt_a (n : ℤ) : (ofInt n).a = n := rfl
@[simp] private lemma ofInt_b (n : ℤ) : (ofInt n).b = 0 := rfl
@[simp] private lemma omega_a : omega.a = 0 := rfl
@[simp] private lemma omega_b : omega.b = 1 := rfl
@[simp] private lemma omegaBar_a : omegaBar.a = 1 := rfl
@[simp] private lemma omegaBar_b : omegaBar.b = -1 := rfl

private lemma norm_nonneg (x : Eis) : 0 ≤ x.norm := by
  unfold norm
  nlinarith [sq_nonneg (2 * x.a + x.b), sq_nonneg x.b]

private lemma norm_eq_zero_iff (x : Eis) : x.norm = 0 ↔ x = 0 := by
  constructor
  · intro h
    unfold norm at h
    have h1 : (2 * x.a + x.b) ^ 2 + 3 * x.b ^ 2 = 0 := by linarith
    have hb : x.b = 0 := by nlinarith
    have ha : x.a = 0 := by nlinarith
    apply Eis.ext <;> simp [ha, hb]
  · intro h; subst h; rfl

private lemma norm_pos_of_ne_zero {x : Eis} (hx : x ≠ 0) : 0 < x.norm := by
  have h1 := norm_nonneg x
  have h2 : x.norm ≠ 0 := fun h => hx ((norm_eq_zero_iff x).mp h)
  omega

private lemma norm_mul (x y : Eis) : (x * y).norm = x.norm * y.norm := by
  simp only [norm, mul_a, mul_b]; ring

private lemma norm_conj (x : Eis) : x.conj.norm = x.norm := by
  simp only [norm, conj_a, conj_b]; ring

private lemma norm_neg (x : Eis) : (-x).norm = x.norm := by
  simp only [norm, neg_a, neg_b]; ring

private lemma norm_ofInt (n : ℤ) : (ofInt n).norm = n * n := by
  simp [ofInt, norm]

private lemma norm_omega : omega.norm = 1 := by decide
private lemma norm_omegaBar : omegaBar.norm = 1 := by decide

private lemma mul_conj (x : Eis) : x * x.conj = ofInt x.norm := by
  apply Eis.ext <;> simp [norm] <;> ring

private lemma conj_add (x y : Eis) : (x + y).conj = x.conj + y.conj := by
  apply Eis.ext <;> simp <;> ring

private lemma conj_sub (x y : Eis) : (x - y).conj = x.conj - y.conj := by
  apply Eis.ext <;> simp <;> ring

private lemma conj_neg (x : Eis) : (-x).conj = -x.conj := by
  apply Eis.ext <;> simp <;> ring

private lemma conj_mul (x y : Eis) : (x * y).conj = x.conj * y.conj := by
  apply Eis.ext <;> simp <;> ring

private lemma conj_conj (x : Eis) : x.conj.conj = x := by
  apply Eis.ext <;> simp

private lemma conj_ofInt (n : ℤ) : (ofInt n).conj = ofInt n := by
  apply Eis.ext <;> simp

private lemma ofInt_mul (n : ℤ) (x : Eis) : ofInt n * x = ⟨n * x.a, n * x.b⟩ := by
  apply Eis.ext <;> simp

private lemma omega_mul_omegaBar : omega * omegaBar = 1 := by
  apply Eis.ext <;> simp

private lemma norm_ne_two (x : Eis) : x.norm ≠ 2 := by
  unfold norm
  intro h
  have h1 : (2 * x.a + x.b) ^ 2 + 3 * x.b ^ 2 = 8 := by linarith
  have hb_lo : -1 ≤ x.b := by nlinarith
  have hb_hi : x.b ≤ 1 := by nlinarith
  have hb_cases : x.b = -1 ∨ x.b = 0 ∨ x.b = 1 := by omega
  rcases hb_cases with hb | hb | hb
  · have hsq : (2 * x.a - 1) ^ 2 = 5 := by nlinarith
    have ha_lo : -1 ≤ x.a := by nlinarith
    have ha_hi : x.a ≤ 2 := by nlinarith
    have : x.a = -1 ∨ x.a = 0 ∨ x.a = 1 ∨ x.a = 2 := by omega
    rcases this with ha | ha | ha | ha <;> nlinarith
  · have hsq : (2 * x.a) ^ 2 = 8 := by nlinarith
    have ha_lo : -1 ≤ x.a := by nlinarith
    have ha_hi : x.a ≤ 1 := by nlinarith
    have : x.a = -1 ∨ x.a = 0 ∨ x.a = 1 := by omega
    rcases this with ha | ha | ha <;> nlinarith
  · have hsq : (2 * x.a + 1) ^ 2 = 5 := by nlinarith
    have ha_lo : -2 ≤ x.a := by nlinarith
    have ha_hi : x.a ≤ 1 := by nlinarith
    have : x.a = -2 ∨ x.a = -1 ∨ x.a = 0 ∨ x.a = 1 := by omega
    rcases this with ha | ha | ha | ha <;> nlinarith

private lemma norm_add_eq (x y : Eis) :
    (x + y).norm = x.norm + y.norm + (x * y.conj).trace := by
  change (add x y).norm = x.norm + y.norm + (mul x y.conj).trace
  simp only [add, mul, conj, norm, trace]; ring

private lemma norm_sub_eq (x y : Eis) :
    (x - y).norm = x.norm + y.norm - (x * y.conj).trace := by
  change (sub x y).norm = x.norm + y.norm - (mul x y.conj).trace
  simp only [sub, mul, conj, norm, trace]; ring

private lemma voronoi_unit_square (a b d : ℤ) (hd : 0 < d) (ha0 : 0 ≤ a) (ha1 : a ≤ d)
    (hb0 : 0 ≤ b) (hb1 : b ≤ d) :
    ∃ da db : ℤ, 3 * ((a - da * d) ^ 2 + (a - da * d) * (b - db * d) + (b - db * d) ^ 2) ≤ d ^ 2 := by
  by_cases hab : a + b ≤ d
  · by_contra h
    push_neg at h
    have h00 := h 0 0
    have h10 := h 1 0
    have h01 := h 0 1
    simp only [zero_mul, one_mul, sub_zero] at h00 h10 h01
    have hw : 0 < (d - a - b) * (3 * (a ^ 2 + a * b + b ^ 2) - d ^ 2) +
        a * (3 * ((a - d) ^ 2 + (a - d) * b + b ^ 2) - d ^ 2) +
        b * (3 * (a ^ 2 + a * (b - d) + (b - d) ^ 2) - d ^ 2) := by
      nlinarith
    have hid : 4 * ((d - a - b) * (3 * (a ^ 2 + a * b + b ^ 2) - d ^ 2) +
        a * (3 * ((a - d) ^ 2 + (a - d) * b + b ^ 2) - d ^ 2) +
        b * (3 * (a ^ 2 + a * (b - d) + (b - d) ^ 2) - d ^ 2)) =
        -d * ((2 * d - 3 * a - 3 * b) ^ 2 + 3 * (a - b) ^ 2) := by ring
    nlinarith [sq_nonneg (2 * d - 3 * a - 3 * b), sq_nonneg (a - b)]
  · have hab' : (d - a) + (d - b) ≤ d := by omega
    by_contra h
    push_neg at h
    have h11 := h 1 1
    have h01 := h 0 1
    have h10 := h 1 0
    simp only [zero_mul, one_mul, sub_zero] at h11 h01 h10
    set a' := d - a
    set b' := d - b
    have h00' : d ^ 2 < 3 * (a' ^ 2 + a' * b' + b' ^ 2) := by
      have : a' ^ 2 + a' * b' + b' ^ 2 = (a - d) ^ 2 + (a - d) * (b - d) + (b - d) ^ 2 := by
        simp only [a', b']; ring
      linarith
    have h10' : d ^ 2 < 3 * ((a' - d) ^ 2 + (a' - d) * b' + b' ^ 2) := by
      have : (a' - d) ^ 2 + (a' - d) * b' + b' ^ 2 = a ^ 2 + a * (b - d) + (b - d) ^ 2 := by
        simp only [a', b']; ring
      linarith
    have h01' : d ^ 2 < 3 * (a' ^ 2 + a' * (b' - d) + (b' - d) ^ 2) := by
      have : a' ^ 2 + a' * (b' - d) + (b' - d) ^ 2 = (a - d) ^ 2 + (a - d) * b + b ^ 2 := by
        simp only [a', b']; ring
      linarith
    have hw : 0 < (d - a' - b') * (3 * (a' ^ 2 + a' * b' + b' ^ 2) - d ^ 2) +
        a' * (3 * ((a' - d) ^ 2 + (a' - d) * b' + b' ^ 2) - d ^ 2) +
        b' * (3 * (a' ^ 2 + a' * (b' - d) + (b' - d) ^ 2) - d ^ 2) := by
      nlinarith
    have hid : 4 * ((d - a' - b') * (3 * (a' ^ 2 + a' * b' + b' ^ 2) - d ^ 2) +
        a' * (3 * ((a' - d) ^ 2 + (a' - d) * b' + b' ^ 2) - d ^ 2) +
        b' * (3 * (a' ^ 2 + a' * (b' - d) + (b' - d) ^ 2) - d ^ 2)) =
        -d * ((2 * d - 3 * a' - 3 * b') ^ 2 + 3 * (a' - b') ^ 2) := by ring
    nlinarith [sq_nonneg (2 * d - 3 * a' - 3 * b'), sq_nonneg (a' - b')]

private lemma round_div (x : Eis) (d : ℤ) (hd : 0 < d) :
    ∃ q : Eis, 3 * (x - ofInt d * q).norm ≤ d * d := by
  let qa := x.a / d
  let ra := x.a % d
  let qb := x.b / d
  let rb := x.b % d
  have hra0 : 0 ≤ ra := Int.emod_nonneg x.a (ne_of_gt hd)
  have hra1 : ra ≤ d := le_of_lt (Int.emod_lt_of_pos x.a hd)
  have hrb0 : 0 ≤ rb := Int.emod_nonneg x.b (ne_of_gt hd)
  have hrb1 : rb ≤ d := le_of_lt (Int.emod_lt_of_pos x.b hd)
  obtain ⟨da, db, hle⟩ := voronoi_unit_square ra rb d hd hra0 hra1 hrb0 hrb1
  refine ⟨⟨qa + da, qb + db⟩, ?_⟩
  have ha_eq : x.a - d * (qa + da) = ra - da * d := by
    have := Int.emod_add_mul_ediv x.a d; linarith
  have hb_eq : x.b - d * (qb + db) = rb - db * d := by
    have := Int.emod_add_mul_ediv x.b d; linarith
  have hnorm : (x - ofInt d * ⟨qa + da, qb + db⟩).norm =
      (ra - da * d) ^ 2 + (ra - da * d) * (rb - db * d) + (rb - db * d) ^ 2 := by
    simp only [norm, sub_a, sub_b, mul_a, mul_b, ofInt_a, ofInt_b, zero_mul, sub_zero,
      add_zero, ha_eq, hb_eq]
    ring
  rw [hnorm]; linarith

private lemma exists_div_rem (x y : Eis) (hy : y ≠ 0) :
    ∃ q r : Eis, x = q * y + r ∧ r.norm < y.norm := by
  have hd : 0 < y.norm := norm_pos_of_ne_zero hy
  obtain ⟨q, hq⟩ := round_div (x * y.conj) y.norm hd
  refine ⟨q, x - q * y, by ring, ?_⟩
  have hmul : (x - q * y) * y.conj = x * y.conj - ofInt y.norm * q := by
    rw [sub_mul, mul_assoc, mul_conj, mul_comm q]
  have h1 : 3 * ((x - q * y).norm * y.norm) ≤ y.norm * y.norm := by
    have h2 : ((x - q * y) * y.conj).norm = (x - q * y).norm * y.norm := by
      rw [norm_mul, norm_conj]
    rw [← h2, hmul]
    exact hq
  nlinarith

private lemma exists_bezout_aux (n : ℕ) :
    ∀ u v : Eis, v.norm.toNat = n →
      ∃ g s t : Eis, g ∣ u ∧ g ∣ v ∧ s * u + t * v = g := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro u v hv
    by_cases hv0 : v = 0
    · subst hv0
      exact ⟨u, 1, 0, dvd_refl u, dvd_zero u, by ring⟩
    · obtain ⟨q, r, hdiv, hlt⟩ := exists_div_rem u v hv0
      have hr_nonneg := norm_nonneg r
      have hr_lt : r.norm.toNat < n := by omega
      obtain ⟨g, s, t, hgv, hgr, hbez⟩ := ih r.norm.toNat hr_lt v r rfl
      refine ⟨g, t, s - t * q, ?_, hgv, ?_⟩
      · rw [hdiv]
        exact dvd_add (dvd_mul_of_dvd_right hgv q) hgr
      · have hr_eq : r = u - q * v := by rw [hdiv]; ring
        rw [← hbez, hr_eq]; ring

private lemma exists_bezout (u v : Eis) :
    ∃ g s t : Eis, g ∣ u ∧ g ∣ v ∧ s * u + t * v = g :=
  exists_bezout_aux v.norm.toNat u v rfl

private def Unimod (u v : Eis) : Prop := ∃ s t : Eis, s * u + t * v = 1

private lemma unimod_of_common_dvd_unit {u v : Eis}
    (h : ∀ d : Eis, d ∣ u → d ∣ v → d.norm = 1) : Unimod u v := by
  obtain ⟨g, s, t, hgu, hgv, hbez⟩ := exists_bezout u v
  have hgn : g.norm = 1 := h g hgu hgv
  refine ⟨s * g.conj, t * g.conj, ?_⟩
  have hgc : g * g.conj = 1 := by
    rw [mul_conj, hgn]; rfl
  calc
    s * g.conj * u + t * g.conj * v = (s * u + t * v) * g.conj := by ring
    _ = g * g.conj := by rw [hbez]
    _ = 1 := hgc

private lemma mul_dvd_of_unimod {a b c : Eis} (hab : Unimod a b) (ha : a ∣ c) (hb : b ∣ c) :
    a * b ∣ c := by
  rcases hab with ⟨s, t, hst⟩
  rcases ha with ⟨ka, rfl⟩
  rcases hb with ⟨kb, hkb⟩
  refine ⟨s * kb + t * ka, ?_⟩
  calc
    a * ka = (s * a + t * b) * (a * ka) := by rw [hst, one_mul]
    _ = s * a * (a * ka) + t * b * (a * ka) := by ring
    _ = s * a * (b * kb) + t * b * (a * ka) := by rw [hkb]
    _ = a * b * (s * kb + t * ka) := by ring

private lemma norm_dvd_of_dvd {a b : Eis} (h : a ∣ b) : a.norm ∣ b.norm := by
  rcases h with ⟨k, rfl⟩
  exact ⟨k.norm, norm_mul a k⟩

end Eis

/-! ### Part 3: Bianchi action on Eisenstein pairs and SL_2(ℤ[ω]) reachability -/

private abbrev EPair := Eis × Eis

private def epAdd (p q : EPair) : EPair := (p.1 + q.1, p.2 + q.2)
private def epSmul (s : Eis) (p : EPair) : EPair := (s * p.1, s * p.2)

private def bendOf (p : EPair) : ℤ := p.1.norm + p.2.norm + 1
private def zOf (p : EPair) : ℤ := p.1.norm - p.2.norm

private def matBend (c1 c2 : EPair) : Column
  | ⟨0, _⟩ => -1
  | ⟨1, _⟩ => bendOf c1
  | ⟨2, _⟩ => bendOf c2
  | ⟨3, _⟩ => bendOf (epAdd c1 c2)
  | ⟨4, _⟩ => bendOf (epAdd c1 (epSmul Eis.omegaBar c2))

private def matZ (c1 c2 : EPair) : Column
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => zOf c1
  | ⟨2, _⟩ => zOf c2
  | ⟨3, _⟩ => zOf (epAdd c1 c2)
  | ⟨4, _⟩ => zOf (epAdd c1 (epSmul Eis.omegaBar c2))

private def Reachable (c1 c2 : EPair) : Prop :=
  ∃ (w : List (Fin 5)) (σ : Equiv.Perm (Fin 5)),
    σ 0 = 0 ∧
    ∀ i : Fin 5,
      columnAfter bends w (σ i) = matBend c1 c2 i ∧
      columnAfter weightedHeights w (σ i) = matZ c1 c2 i

private lemma reflect_comp_perm (c : Column) (σ : Equiv.Perm (Fin 5)) (k : Fin 5) :
    ∀ i : Fin 5, reflect c (σ k) (σ i) = reflect (c ∘ σ) k i := by
  intro i
  have hsum :
      c (σ 0) + c (σ 1) + c (σ 2) + c (σ 3) + c (σ 4) =
      c 0 + c 1 + c 2 + c 3 + c 4 := by
    have hs := Equiv.sum_comp σ c
    simpa [Fin.sum_univ_five] using hs
  simp only [reflect, Function.update, Function.comp_apply]
  by_cases hik : i = k
  · subst hik
    simp [hsum]
  · have hne : σ i ≠ σ k := fun h => hik (σ.injective h)
    simp [hik, hne]

private lemma reachable_step (c1 c2 c1' c2' : EPair) (k : Fin 5) (τ : Equiv.Perm (Fin 5))
    (hτ0 : τ 0 = 0)
    (hb : ∀ i : Fin 5, reflect (matBend c1 c2) k (τ i) = matBend c1' c2' i)
    (hz : ∀ i : Fin 5, reflect (matZ c1 c2) k (τ i) = matZ c1' c2' i)
    (h : Reachable c1 c2) : Reachable c1' c2' := by
  rcases h with ⟨w, σ, hσ0, hmatch⟩
  refine ⟨σ k :: w, τ.trans σ, ?_, ?_⟩
  · simp [hτ0, hσ0]
  · intro i
    have hcb : (columnAfter bends w ∘ σ) = matBend c1 c2 := funext fun j => (hmatch j).1
    have hcz : (columnAfter weightedHeights w ∘ σ) = matZ c1 c2 := funext fun j => (hmatch j).2
    constructor
    · simp only [columnAfter, Equiv.trans_apply]
      rw [reflect_comp_perm, hcb, hb]
    · simp only [columnAfter, Equiv.trans_apply]
      rw [reflect_comp_perm, hcz, hz]

private lemma reachable_root : Reachable (1, 0) (0, 1) := by
  refine ⟨[], Equiv.refl _, rfl, ?_⟩
  intro i
  fin_cases i <;>
    simp [columnAfter, bends, weightedHeights, matBend, matZ, bendOf, zOf,
      epAdd, epSmul, Eis.norm]

private lemma bendOf_smul_unit (u : Eis) (hu : u.norm = 1) (p : EPair) :
    bendOf (epSmul u p) = bendOf p := by
  simp only [bendOf, epSmul, Eis.norm_mul, hu, one_mul]

private lemma zOf_smul_unit (u : Eis) (hu : u.norm = 1) (p : EPair) :
    zOf (epSmul u p) = zOf p := by
  simp only [zOf, epSmul, Eis.norm_mul, hu, one_mul]

private lemma reachable_scale (u : Eis) (hu : u.norm = 1) {c1 c2 : EPair}
    (h : Reachable c1 c2) : Reachable (epSmul u c1) (epSmul u c2) := by
  rcases h with ⟨w, σ, hσ0, hmatch⟩
  refine ⟨w, σ, hσ0, ?_⟩
  intro i
  have hadd1 : epAdd (epSmul u c1) (epSmul u c2) = epSmul u (epAdd c1 c2) := by
    ext <;> simp [epAdd, epSmul] <;> ring
  have hadd2 : epAdd (epSmul u c1) (epSmul u (epSmul Eis.omegaBar c2)) =
      epSmul u (epAdd c1 (epSmul Eis.omegaBar c2)) := by
    ext <;> simp [epAdd, epSmul] <;> ring
  have hcomm : epSmul Eis.omegaBar (epSmul u c2) = epSmul u (epSmul Eis.omegaBar c2) := by
    ext <;> simp [epSmul] <;> ring
  fin_cases i
  · exact hmatch 0
  · simpa [matBend, matZ, bendOf_smul_unit u hu, zOf_smul_unit u hu] using hmatch 1
  · simpa [matBend, matZ, bendOf_smul_unit u hu, zOf_smul_unit u hu] using hmatch 2
  · simpa [matBend, matZ, hadd1, bendOf_smul_unit u hu, zOf_smul_unit u hu] using hmatch 3
  · simpa [matBend, matZ, hcomm, hadd2, bendOf_smul_unit u hu, zOf_smul_unit u hu] using hmatch 4

private lemma reachable_G1 {c1 c2 : EPair} (h : Reachable c1 c2) :
    Reachable (epAdd c1 c2) (epSmul Eis.omegaBar c2) := by
  apply reachable_step c1 c2 _ _ 1 (Equiv.swap 1 3) (by decide) _ _ h
  · intro i
    fin_cases i <;>
      simp [reflect, Function.update, Equiv.swap_apply_def, matBend, bendOf, epAdd, epSmul,
        Eis.norm] <;> ring
  · intro i
    fin_cases i <;>
      simp [reflect, Function.update, Equiv.swap_apply_def, matZ, zOf, epAdd, epSmul,
        Eis.norm] <;> ring

private lemma reachable_G2 {c1 c2 : EPair} (h : Reachable c1 c2) :
    Reachable (epSmul Eis.omega c1) (epAdd c1 c2) := by
  apply reachable_step c1 c2 _ _ 2 (Equiv.swap 2 3) (by decide) _ _ h
  · intro i
    fin_cases i <;>
      simp [reflect, Function.update, Equiv.swap_apply_def, matBend, bendOf, epAdd, epSmul,
        Eis.norm] <;> ring
  · intro i
    fin_cases i <;>
      simp [reflect, Function.update, Equiv.swap_apply_def, matZ, zOf, epAdd, epSmul,
        Eis.norm] <;> ring

private lemma reachable_G3 {c1 c2 : EPair} (h : Reachable c1 c2) :
    Reachable c1 (epSmul Eis.omegaBar c2) := by
  apply reachable_step c1 c2 _ _ 3 (Equiv.swap 3 4) (by decide) _ _ h
  · intro i
    fin_cases i <;>
      simp [reflect, Function.update, Equiv.swap_apply_def, matBend, bendOf, epAdd, epSmul,
        Eis.norm] <;> ring
  · intro i
    fin_cases i <;>
      simp [reflect, Function.update, Equiv.swap_apply_def, matZ, zOf, epAdd, epSmul,
        Eis.norm] <;> ring

private lemma reachable_G4 {c1 c2 : EPair} (h : Reachable c1 c2) :
    Reachable c1 (epSmul Eis.omega c2) := by
  apply reachable_step c1 c2 _ _ 4 (Equiv.swap 3 4) (by decide) _ _ h
  · intro i
    fin_cases i <;>
      simp [reflect, Function.update, Equiv.swap_apply_def, matBend, bendOf, epAdd, epSmul,
        Eis.norm] <;> ring
  · intro i
    fin_cases i <;>
      simp [reflect, Function.update, Equiv.swap_apply_def, matZ, zOf, epAdd, epSmul,
        Eis.norm] <;> ring

private lemma epSmul_smul (r s : Eis) (p : EPair) :
    epSmul r (epSmul s p) = epSmul (r * s) p := by
  ext <;> simp [epSmul, mul_assoc]

private lemma epSmul_one (p : EPair) : epSmul 1 p = p := by
  ext <;> simp [epSmul]

private lemma reachable_L1 {c1 c2 : EPair} (h : Reachable c1 c2) :
    Reachable (epAdd c1 c2) c2 := by
  have h1 := reachable_G4 (reachable_G1 h)
  rwa [epSmul_smul, Eis.omega_mul_omegaBar, epSmul_one] at h1

private lemma reachable_L_omega {c1 c2 : EPair} (h : Reachable c1 c2) :
    Reachable (epAdd c1 (epSmul Eis.omega c2)) c2 := by
  have h1 := reachable_G3 (reachable_L1 (reachable_G4 h))
  rwa [epSmul_smul, mul_comm Eis.omegaBar Eis.omega, Eis.omega_mul_omegaBar, epSmul_one] at h1

private lemma reachable_L_neg1 {c1 c2 : EPair} (h : Reachable c1 c2) :
    Reachable (epAdd c1 (epSmul (-1) c2)) c2 := by
  have h1 := reachable_G3 (reachable_G3 (reachable_G3
    (reachable_L1 (reachable_G4 (reachable_G4 (reachable_G4 h))))))
  have hw3 : Eis.omega * (Eis.omega * Eis.omega) = -1 := by apply Eis.ext <;> simp
  have hwb3 : Eis.omegaBar * (Eis.omegaBar * (Eis.omegaBar * (-1 : Eis))) = 1 := by
    apply Eis.ext <;> simp
  simpa only [epSmul_smul, hw3, hwb3, epSmul_one] using h1

private lemma reachable_L_neg_omega {c1 c2 : EPair} (h : Reachable c1 c2) :
    Reachable (epAdd c1 (epSmul (-Eis.omega) c2)) c2 := by
  have h1 := reachable_G3 (reachable_L_neg1 (reachable_G4 h))
  have hneg : (-1 : Eis) * Eis.omega = -Eis.omega := by ring
  simpa only [epSmul_smul, hneg, mul_comm Eis.omegaBar Eis.omega,
    Eis.omega_mul_omegaBar, epSmul_one] using h1

private lemma epAdd_assoc (p q r : EPair) : epAdd (epAdd p q) r = epAdd p (epAdd q r) := by
  ext <;> simp [epAdd, add_assoc]

private lemma epAdd_smul (r s : Eis) (p : EPair) :
    epAdd (epSmul r p) (epSmul s p) = epSmul (r + s) p := by
  ext <;> simp [epAdd, epSmul] <;> ring

private lemma reachable_L_int_a (n : ℕ) {c1 c2 : EPair} (h : Reachable c1 c2) :
    Reachable (epAdd c1 (epSmul ⟨(n : ℤ), 0⟩ c2)) c2 := by
  induction n with
  | zero =>
    have : epAdd c1 (epSmul ⟨0, 0⟩ c2) = c1 := by
      ext <;> (simp only [epAdd, epSmul]; apply Eis.ext <;> simp)
    simpa [Nat.cast_zero] using (by rwa [this] : Reachable (epAdd c1 (epSmul ⟨0, 0⟩ c2)) c2)
  | succ n ih =>
    have h1 := reachable_L1 ih
    have heq : epAdd (epAdd c1 (epSmul ⟨(n : ℤ), 0⟩ c2)) c2 =
        epAdd c1 (epSmul ⟨((n + 1 : ℕ) : ℤ), 0⟩ c2) := by
      ext <;> (simp only [epAdd, epSmul]; apply Eis.ext <;> simp <;> ring)
    rwa [heq] at h1

private lemma reachable_L_neg_int_a (n : ℕ) {c1 c2 : EPair} (h : Reachable c1 c2) :
    Reachable (epAdd c1 (epSmul ⟨-(n : ℤ), 0⟩ c2)) c2 := by
  induction n with
  | zero =>
    have : epAdd c1 (epSmul ⟨0, 0⟩ c2) = c1 := by
      ext <;> (simp only [epAdd, epSmul]; apply Eis.ext <;> simp)
    simpa [Nat.cast_zero] using (by rwa [this] : Reachable (epAdd c1 (epSmul ⟨0, 0⟩ c2)) c2)
  | succ n ih =>
    have h1 := reachable_L_neg1 ih
    have heq : epAdd (epAdd c1 (epSmul ⟨-(n : ℤ), 0⟩ c2)) (epSmul (-1) c2) =
        epAdd c1 (epSmul ⟨-((n + 1 : ℕ) : ℤ), 0⟩ c2) := by
      ext <;> (simp only [epAdd, epSmul]; apply Eis.ext <;> simp <;> ring)
    rwa [heq] at h1

private lemma reachable_L_int_b (n : ℕ) {c1 c2 : EPair} (h : Reachable c1 c2) :
    Reachable (epAdd c1 (epSmul ⟨0, (n : ℤ)⟩ c2)) c2 := by
  induction n with
  | zero =>
    have : epAdd c1 (epSmul ⟨0, 0⟩ c2) = c1 := by
      ext <;> (simp only [epAdd, epSmul]; apply Eis.ext <;> simp)
    simpa [Nat.cast_zero] using (by rwa [this] : Reachable (epAdd c1 (epSmul ⟨0, 0⟩ c2)) c2)
  | succ n ih =>
    have h1 := reachable_L_omega ih
    have heq : epAdd (epAdd c1 (epSmul ⟨0, (n : ℤ)⟩ c2)) (epSmul Eis.omega c2) =
        epAdd c1 (epSmul ⟨0, ((n + 1 : ℕ) : ℤ)⟩ c2) := by
      ext <;> (simp only [epAdd, epSmul]; apply Eis.ext <;> simp <;> ring)
    rwa [heq] at h1

private lemma reachable_L_neg_int_b (n : ℕ) {c1 c2 : EPair} (h : Reachable c1 c2) :
    Reachable (epAdd c1 (epSmul ⟨0, -(n : ℤ)⟩ c2)) c2 := by
  induction n with
  | zero =>
    have : epAdd c1 (epSmul ⟨0, 0⟩ c2) = c1 := by
      ext <;> (simp only [epAdd, epSmul]; apply Eis.ext <;> simp)
    simpa [Nat.cast_zero] using (by rwa [this] : Reachable (epAdd c1 (epSmul ⟨0, 0⟩ c2)) c2)
  | succ n ih =>
    have h1 := reachable_L_neg_omega ih
    have heq : epAdd (epAdd c1 (epSmul ⟨0, -(n : ℤ)⟩ c2)) (epSmul (-Eis.omega) c2) =
        epAdd c1 (epSmul ⟨0, -((n + 1 : ℕ) : ℤ)⟩ c2) := by
      ext <;> (simp only [epAdd, epSmul]; apply Eis.ext <;> simp <;> ring)
    rwa [heq] at h1

private lemma reachable_L (q : Eis) {c1 c2 : EPair} (h : Reachable c1 c2) :
    Reachable (epAdd c1 (epSmul q c2)) c2 := by
  have ha : Reachable (epAdd c1 (epSmul ⟨q.a, 0⟩ c2)) c2 := by
    cases hqa : q.a with
    | ofNat n => exact reachable_L_int_a n h
    | negSucc n =>
      have : (Int.negSucc n) = -((n + 1 : ℕ) : ℤ) := by omega
      rw [this]; exact reachable_L_neg_int_a (n + 1) h
  have hb : Reachable (epAdd (epAdd c1 (epSmul ⟨q.a, 0⟩ c2)) (epSmul ⟨0, q.b⟩ c2)) c2 := by
    cases hqb : q.b with
    | ofNat n => exact reachable_L_int_b n ha
    | negSucc n =>
      have : (Int.negSucc n) = -((n + 1 : ℕ) : ℤ) := by omega
      rw [this]; exact reachable_L_neg_int_b (n + 1) ha
  have heq : epAdd (epAdd c1 (epSmul ⟨q.a, 0⟩ c2)) (epSmul ⟨0, q.b⟩ c2) =
      epAdd c1 (epSmul q c2) := by
    rw [epAdd_assoc, epAdd_smul]
    have hq : (⟨q.a, 0⟩ : Eis) + ⟨0, q.b⟩ = q := by apply Eis.ext <;> simp
    rw [hq]
  rwa [heq] at hb

private lemma reachable_U1 {c1 c2 : EPair} (h : Reachable c1 c2) :
    Reachable c1 (epAdd c1 c2) := by
  have h1 := reachable_G4 (reachable_scale Eis.omegaBar Eis.norm_omegaBar (reachable_G2 h))
  have hc1 : epSmul Eis.omegaBar (epSmul Eis.omega c1) = c1 := by
    rw [epSmul_smul, mul_comm Eis.omegaBar Eis.omega, Eis.omega_mul_omegaBar, epSmul_one]
  have hc2 : epSmul Eis.omega (epSmul Eis.omegaBar (epAdd c1 c2)) = epAdd c1 c2 := by
    rw [epSmul_smul, Eis.omega_mul_omegaBar, epSmul_one]
  rwa [hc1, hc2] at h1

private lemma reachable_swap_sign {c1 c2 : EPair} (h : Reachable c1 c2) :
    Reachable c2 (epSmul (-1) c1) := by
  -- L(1) then U(-1) then L(1) maps (c1, c2) -> (c1+c2, c2) -> ... wait:
  -- Check: L(-1): (c1 - c2, c2); U(1): (c1 - c2, c1); L(-1): (-c2, c1); scale by (-1): (c2, -c1)!!
  have h1 := reachable_L (-1) h
  have h2 := reachable_U1 h1
  have h3 := reachable_L (-1) h2
  have h4 := reachable_scale (-1) (by decide) h3
  have hc1 : epSmul (-1) (epAdd (epAdd c1 (epSmul (-1) c2))
      (epSmul (-1) (epAdd (epAdd c1 (epSmul (-1) c2)) c2))) = c2 := by
    ext <;> simp [epAdd, epSmul] <;> ring
  have hc2 : epSmul (-1) (epAdd (epAdd c1 (epSmul (-1) c2)) c2) = epSmul (-1) c1 := by
    ext <;> simp [epAdd, epSmul] <;> ring
  rwa [hc1, hc2] at h4

private lemma reachable_U (q : Eis) {c1 c2 : EPair} (h : Reachable c1 c2) :
    Reachable c1 (epAdd c2 (epSmul q c1)) := by
  -- Conjugate L(-q) by swap_sign!
  -- (c1, c2) -swap-> (c2, -c1) -L(-q)-> (c2 + q*c1, -c1) -swap-> (-c1, -(c2 + q*c1)) -scale(-1)-> (c1, c2 + q*c1)
  have h1 := reachable_swap_sign h
  have h2 := reachable_L (-q) h1
  have h3 := reachable_swap_sign h2
  have h4 := reachable_scale (-1) (by decide) h3
  have hc1 : epSmul (-1) (epSmul (-1) c1) = c1 := by
    ext <;> simp [epSmul] <;> ring
  have hc2 : epSmul (-1) (epSmul (-1) (epAdd c2 (epSmul (-q) (epSmul (-1) c1)))) =
      epAdd c2 (epSmul q c1) := by
    ext <;> simp [epAdd, epSmul] <;> ring
  rwa [hc1, hc2] at h4

private lemma Eis.unit_cases {u : Eis} (hu : u.norm = 1) :
    u = 1 ∨ u = Eis.omega ∨ u = Eis.omega * Eis.omega ∨
    u = Eis.omega * Eis.omega * Eis.omega ∨
    u = Eis.omega * Eis.omega * Eis.omega * Eis.omega ∨
    u = Eis.omega * Eis.omega * Eis.omega * Eis.omega * Eis.omega := by
  have h1 : (2 * u.a + u.b) ^ 2 + 3 * u.b ^ 2 = 4 := by
    unfold Eis.norm at hu; linarith
  have hb_lo : -1 ≤ u.b := by nlinarith
  have hb_hi : u.b ≤ 1 := by nlinarith
  have hb : u.b = -1 ∨ u.b = 0 ∨ u.b = 1 := by omega
  rcases hb with hb | hb | hb
  · have ha_lo : 0 ≤ u.a := by nlinarith
    have ha_hi : u.a ≤ 1 := by nlinarith
    have ha : u.a = 0 ∨ u.a = 1 := by omega
    rcases ha with ha | ha
    · right; right; right; right; left; apply Eis.ext <;> simp [ha, hb]
    · right; right; right; right; right; apply Eis.ext <;> simp [ha, hb]
  · have ha_lo : -1 ≤ u.a := by nlinarith
    have ha_hi : u.a ≤ 1 := by nlinarith
    have ha : u.a = -1 ∨ u.a = 0 ∨ u.a = 1 := by omega
    rcases ha with ha | ha | ha
    · right; right; right; left; apply Eis.ext <;> simp [ha, hb]
    · exfalso; nlinarith
    · left; apply Eis.ext <;> simp [ha, hb]
  · have ha_lo : -1 ≤ u.a := by nlinarith
    have ha_hi : u.a ≤ 0 := by nlinarith
    have ha : u.a = -1 ∨ u.a = 0 := by omega
    rcases ha with ha | ha
    · right; right; left; apply Eis.ext <;> simp [ha, hb]
    · right; left; apply Eis.ext <;> simp [ha, hb]

private lemma reachable_scale_c2 (u : Eis) (hu : u.norm = 1) {c1 c2 : EPair}
    (h : Reachable c1 c2) : Reachable c1 (epSmul u c2) := by
  rcases Eis.unit_cases hu with rfl | rfl | rfl | rfl | rfl | rfl
  · simpa [epSmul_one] using h
  · exact reachable_G4 h
  · simpa [epSmul_smul, mul_assoc] using reachable_G4 (reachable_G4 h)
  · simpa [epSmul_smul, mul_assoc] using reachable_G4 (reachable_G4 (reachable_G4 h))
  · simpa [epSmul_smul, mul_assoc] using reachable_G4 (reachable_G4 (reachable_G4 (reachable_G4 h)))
  · simpa [epSmul_smul, mul_assoc] using
      reachable_G4 (reachable_G4 (reachable_G4 (reachable_G4 (reachable_G4 h))))

private lemma reachable_sl2_aux (n : ℕ) :
    ∀ c1 c2 : EPair, c1.1 * c2.2 - c1.2 * c2.1 = 1 →
      c1.1.norm.toNat + c2.1.norm.toNat = n → Reachable c1 c2 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro c1 c2 hdet hsum
    by_cases h20 : c2.1 = 0
    · have hu : c1.1 * c2.2 = 1 := by
        rw [h20, mul_zero, sub_zero] at hdet; exact hdet
      have hnu : c1.1.norm = 1 ∧ c2.2.norm = 1 := by
        have h := congrArg Eis.norm hu
        rw [Eis.norm_mul] at h
        have hn1 := Eis.norm_nonneg c1.1
        have hn2 := Eis.norm_nonneg c2.2
        change c1.1.norm * c2.2.norm = 1 at h
        have hp1 : 1 ≤ c1.1.norm := by
          by_contra hlt; have : c1.1.norm = 0 := by omega
          rw [this, zero_mul] at h; omega
        have hp2 : 1 ≤ c2.2.norm := by
          by_contra hlt; have : c2.2.norm = 0 := by omega
          rw [this, mul_zero] at h; omega
        constructor <;> nlinarith
      have hq : Reachable (1, c2.2 * c1.2) (0, 1) := by
        have h0 := reachable_L (c2.2 * c1.2) reachable_root
        have heq : epAdd (1, 0) (epSmul (c2.2 * c1.2) (0, 1)) = (1, c2.2 * c1.2) := by
          ext <;> simp [epAdd, epSmul]
        rwa [heq] at h0
      have hnu2 : (c2.2 * c2.2).norm = 1 := by rw [Eis.norm_mul, hnu.2, mul_one]
      have hq2 := reachable_scale_c2 (c2.2 * c2.2) hnu2 hq
      have hsc := reachable_scale c1.1 hnu.1 hq2
      have hc1 : epSmul c1.1 (1, c2.2 * c1.2) = c1 := by
        ext
        · simp [epSmul]
        · simp only [epSmul]
          calc c1.1 * (c2.2 * c1.2) = (c1.1 * c2.2) * c1.2 := by ring
            _ = 1 * c1.2 := by rw [hu]
            _ = c1.2 := one_mul _
      have hc2 : epSmul c1.1 (epSmul (c2.2 * c2.2) (0, 1)) = c2 := by
        ext
        · simp [epSmul, h20]
        · simp only [epSmul, mul_one]
          calc c1.1 * (c2.2 * c2.2) = (c1.1 * c2.2) * c2.2 := by ring
            _ = 1 * c2.2 := by rw [hu]
            _ = c2.2 := one_mul _
      rwa [hc1, hc2] at hsc
    · by_cases h10 : c1.1 = 0
      · have hrec : Reachable c2 (epSmul (-1) c1) := by
          have hu : c2.1 * (-c1.2) = 1 := by
            rw [h10, zero_mul, zero_sub] at hdet
            linear_combination hdet
          have hnu : c2.1.norm = 1 ∧ (-c1.2).norm = 1 := by
            have h := congrArg Eis.norm hu
            rw [Eis.norm_mul] at h
            have hn1 := Eis.norm_nonneg c2.1
            have hn2 := Eis.norm_nonneg (-c1.2)
            change c2.1.norm * (-c1.2).norm = 1 at h
            have hp1 : 1 ≤ c2.1.norm := by
              by_contra hlt; have : c2.1.norm = 0 := by omega
              rw [this, zero_mul] at h; omega
            have hp2 : 1 ≤ (-c1.2).norm := by
              by_contra hlt; have : (-c1.2).norm = 0 := by omega
              rw [this, mul_zero] at h; omega
            constructor <;> nlinarith
          have hq : Reachable (1, (-c1.2) * c2.2) (0, 1) := by
            have h0 := reachable_L ((-c1.2) * c2.2) reachable_root
            have heq : epAdd (1, 0) (epSmul ((-c1.2) * c2.2) (0, 1)) = (1, (-c1.2) * c2.2) := by
              ext <;> simp [epAdd, epSmul]
            rwa [heq] at h0
          have hnu2 : ((-c1.2) * (-c1.2)).norm = 1 := by rw [Eis.norm_mul, hnu.2, mul_one]
          have hq2 := reachable_scale_c2 ((-c1.2) * (-c1.2)) hnu2 hq
          have hsc := reachable_scale c2.1 hnu.1 hq2
          have ha : epSmul c2.1 (1, (-c1.2) * c2.2) = c2 := by
            ext
            · simp [epSmul]
            · simp only [epSmul]
              calc c2.1 * ((-c1.2) * c2.2) = (c2.1 * (-c1.2)) * c2.2 := by ring
                _ = 1 * c2.2 := by rw [hu]
                _ = c2.2 := one_mul _
          have hb : epSmul c2.1 (epSmul ((-c1.2) * (-c1.2)) (0, 1)) = epSmul (-1) c1 := by
            ext
            · simp [epSmul, h10]
            · simp only [epSmul, mul_one]
              calc c2.1 * ((-c1.2) * (-c1.2)) = (c2.1 * (-c1.2)) * (-c1.2) := by ring
                _ = 1 * (-c1.2) := by rw [hu]
                _ = -1 * c1.2 := by ring
          rwa [ha, hb] at hsc
        have hback := reachable_scale (-1) (by decide) (reachable_swap_sign hrec)
        have ha : epSmul (-1) (epSmul (-1) c1) = c1 := by ext <;> simp [epSmul] <;> ring
        have hb : epSmul (-1) (epSmul (-1) c2) = c2 := by ext <;> simp [epSmul] <;> ring
        rwa [ha, hb] at hback
      · by_cases hle : c2.1.norm ≤ c1.1.norm
        · obtain ⟨q, r, hdiv, hlt⟩ := Eis.exists_div_rem c1.1 c2.1 h20
          let c1' : EPair := epAdd c1 (epSmul (-q) c2)
          have hr_eq : c1'.1 = r := by
            simp only [c1', epAdd, epSmul]; rw [hdiv]; ring
          have hdet' : c1'.1 * c2.2 - c1'.2 * c2.1 = 1 := by
            simp only [c1', epAdd, epSmul]; linear_combination hdet
          have hn1 := Eis.norm_nonneg r
          have hn2 := Eis.norm_nonneg c2.1
          have hn0 := Eis.norm_nonneg c1.1
          have hlt_nat : c1'.1.norm.toNat + c2.1.norm.toNat < n := by
            rw [hr_eq]; omega
          have hrec := ih _ hlt_nat c1' c2 hdet' rfl
          have hstep := reachable_L q hrec
          have heq : epAdd c1' (epSmul q c2) = c1 := by
            ext <;> simp [c1', epAdd, epSmul] <;> ring
          rwa [heq] at hstep
        · obtain ⟨q, r, hdiv, hlt⟩ := Eis.exists_div_rem c2.1 c1.1 h10
          let c2' : EPair := epAdd c2 (epSmul (-q) c1)
          have hr_eq : c2'.1 = r := by
            simp only [c2', epAdd, epSmul]; rw [hdiv]; ring
          have hdet' : c1.1 * c2'.2 - c1.2 * c2'.1 = 1 := by
            simp only [c2', epAdd, epSmul]; linear_combination hdet
          have hn1 := Eis.norm_nonneg r
          have hn2 := Eis.norm_nonneg c1.1
          have hn0 := Eis.norm_nonneg c2.1
          have hlt_nat : c1.1.norm.toNat + c2'.1.norm.toNat < n := by
            rw [hr_eq]; omega
          have hrec := ih _ hlt_nat c1 c2' hdet' rfl
          have hstep := reachable_U q hrec
          have heq : epAdd c2' (epSmul q c1) = c2 := by
            ext <;> simp [c2', epAdd, epSmul] <;> ring
          rwa [heq] at hstep

private lemma occursOffPlane_of_unimod {u v : Eis} (huni : Eis.Unimod u v)
    (hne : u.norm ≠ v.norm) : occursOffPlane (u.norm + v.norm + 1) := by
  rcases huni with ⟨s, t, hst⟩
  have hdet : u * s - v * (-t) = 1 := by linear_combination hst
  obtain ⟨w, σ, _, hmatch⟩ := reachable_sl2_aux _ (u, v) (-t, s) hdet rfl
  refine ⟨w, σ 1, ?_, ?_⟩
  · exact (hmatch 1).1
  · rw [(hmatch 1).2]
    change u.norm - v.norm ≠ 0
    omega

/-! ### Part 4: Eisenstein quaternion order O = ℤ[ω] ⊕ ℤ[ω] j -/

private structure EQuat where
  u : Eis
  v : Eis
  deriving DecidableEq

namespace EQuat

private lemma ext {x y : EQuat} (hu : x.u = y.u) (hv : x.v = y.v) : x = y := by
  cases x; cases y; congr

private def zero : EQuat := ⟨0, 0⟩
private def one : EQuat := ⟨1, 0⟩
private def ofEis (z : Eis) : EQuat := ⟨z, 0⟩
private def ofInt (n : ℤ) : EQuat := ⟨Eis.ofInt n, 0⟩
private def add (x y : EQuat) : EQuat := ⟨x.u + y.u, x.v + y.v⟩
private def neg (x : EQuat) : EQuat := ⟨-x.u, -x.v⟩
private def sub (x y : EQuat) : EQuat := ⟨x.u - y.u, x.v - y.v⟩
private def mul (x y : EQuat) : EQuat :=
  ⟨x.u * y.u - x.v * y.v.conj, x.u * y.v + x.v * y.u.conj⟩
private def conj (x : EQuat) : EQuat := ⟨x.u.conj, -x.v⟩
private def norm (x : EQuat) : ℤ := x.u.norm + x.v.norm

private instance : Zero EQuat := ⟨zero⟩
private instance : One EQuat := ⟨one⟩
private instance : Add EQuat := ⟨add⟩
private instance : Neg EQuat := ⟨neg⟩
private instance : Sub EQuat := ⟨sub⟩
private instance : Mul EQuat := ⟨mul⟩

@[simp] private lemma zero_u : (0 : EQuat).u = 0 := rfl
@[simp] private lemma zero_v : (0 : EQuat).v = 0 := rfl
@[simp] private lemma one_u : (1 : EQuat).u = 1 := rfl
@[simp] private lemma one_v : (1 : EQuat).v = 0 := rfl
@[simp] private lemma add_u (x y : EQuat) : (x + y).u = x.u + y.u := rfl
@[simp] private lemma add_v (x y : EQuat) : (x + y).v = x.v + y.v := rfl
@[simp] private lemma neg_u (x : EQuat) : (-x).u = -x.u := rfl
@[simp] private lemma neg_v (x : EQuat) : (-x).v = -x.v := rfl
@[simp] private lemma sub_u (x y : EQuat) : (x - y).u = x.u - y.u := rfl
@[simp] private lemma sub_v (x y : EQuat) : (x - y).v = x.v - y.v := rfl
@[simp] private lemma mul_u (x y : EQuat) : (x * y).u = x.u * y.u - x.v * y.v.conj := rfl
@[simp] private lemma mul_v (x y : EQuat) : (x * y).v = x.u * y.v + x.v * y.u.conj := rfl
@[simp] private lemma conj_u (x : EQuat) : x.conj.u = x.u.conj := rfl
@[simp] private lemma conj_v (x : EQuat) : x.conj.v = -x.v := rfl
@[simp] private lemma ofEis_u (z : Eis) : (ofEis z).u = z := rfl
@[simp] private lemma ofEis_v (z : Eis) : (ofEis z).v = 0 := rfl
@[simp] private lemma ofInt_u (n : ℤ) : (ofInt n).u = Eis.ofInt n := rfl
@[simp] private lemma ofInt_v (n : ℤ) : (ofInt n).v = 0 := rfl

private lemma qmul_assoc (x y z : EQuat) : (x * y) * z = x * (y * z) := by
  apply EQuat.ext <;> simp only [mul_u, mul_v, Eis.conj_add, Eis.conj_sub, Eis.conj_mul, Eis.conj_conj] <;> ring

private lemma qone_mul (x : EQuat) : 1 * x = x := by
  apply EQuat.ext <;> simp

private lemma qmul_one (x : EQuat) : x * 1 = x := by
  apply EQuat.ext <;> simp [show (1 : Eis).conj = 1 by apply Eis.ext <;> simp,
    show (0 : Eis).conj = 0 by apply Eis.ext <;> simp]

private lemma qleft_distrib (x y z : EQuat) : x * (y + z) = x * y + x * z := by
  apply EQuat.ext <;> simp only [mul_u, mul_v, add_u, add_v, Eis.conj_add] <;> ring

private lemma qright_distrib (x y z : EQuat) : (x + y) * z = x * z + y * z := by
  apply EQuat.ext <;> simp only [mul_u, mul_v, add_u, add_v] <;> ring

private lemma qleft_sub_distrib (x y z : EQuat) : x * (y - z) = x * y - x * z := by
  apply EQuat.ext <;> simp only [mul_u, mul_v, sub_u, sub_v, Eis.conj_sub] <;> ring

private lemma qright_sub_distrib (x y z : EQuat) : (x - y) * z = x * z - y * z := by
  apply EQuat.ext <;> simp only [mul_u, mul_v, sub_u, sub_v] <;> ring

private lemma qzero_mul (x : EQuat) : 0 * x = 0 := by
  apply EQuat.ext <;> simp

private lemma qmul_zero (x : EQuat) : x * 0 = 0 := by
  apply EQuat.ext <;> simp [show (0 : Eis).conj = 0 by apply Eis.ext <;> simp]

private lemma ofInt_mul (n : ℤ) (x : EQuat) : ofInt n * x = ⟨Eis.ofInt n * x.u, Eis.ofInt n * x.v⟩ := by
  apply EQuat.ext <;> simp

private lemma mul_ofInt (x : EQuat) (n : ℤ) : x * ofInt n = ofInt n * x := by
  apply EQuat.ext <;> simp [Eis.conj_ofInt, show (0 : Eis).conj = 0 by apply Eis.ext <;> simp] <;> ring

private lemma ofEis_mul (z : Eis) (x : EQuat) : ofEis z * x = ⟨z * x.u, z * x.v⟩ := by
  apply EQuat.ext <;> simp

private lemma mul_conj (x : EQuat) : x * x.conj = ofInt x.norm := by
  apply EQuat.ext
  · change x.u * x.u.conj - x.v * (-x.v).conj = Eis.ofInt (x.u.norm + x.v.norm)
    rw [Eis.conj_neg, mul_neg, sub_neg_eq_add, Eis.mul_conj, Eis.mul_conj]
    apply Eis.ext <;> simp
  · change x.u * (-x.v) + x.v * x.u.conj.conj = 0
    rw [Eis.conj_conj]; ring

private lemma conj_mul_self (x : EQuat) : x.conj * x = ofInt x.norm := by
  apply EQuat.ext
  · change x.u.conj * x.u - (-x.v) * x.v.conj = Eis.ofInt (x.u.norm + x.v.norm)
    rw [mul_comm x.u.conj x.u, neg_mul, sub_neg_eq_add, Eis.mul_conj, Eis.mul_conj]
    apply Eis.ext <;> simp
  · change x.u.conj * x.v + (-x.v) * x.u.conj = 0
    ring

private lemma norm_nonneg (x : EQuat) : 0 ≤ x.norm := by
  unfold norm
  linarith [Eis.norm_nonneg x.u, Eis.norm_nonneg x.v]

private lemma norm_eq_zero_iff (x : EQuat) : x.norm = 0 ↔ x = 0 := by
  constructor
  · intro h
    unfold norm at h
    have hu0 : x.u.norm = 0 := by linarith [Eis.norm_nonneg x.u, Eis.norm_nonneg x.v]
    have hv0 : x.v.norm = 0 := by linarith [Eis.norm_nonneg x.u, Eis.norm_nonneg x.v]
    have hu := (Eis.norm_eq_zero_iff x.u).mp hu0
    have hv := (Eis.norm_eq_zero_iff x.v).mp hv0
    apply EQuat.ext <;> simp [hu, hv, Zero.zero, zero]
  · intro h; subst h; rfl

private lemma norm_pos_of_ne_zero {x : EQuat} (hx : x ≠ 0) : 0 < x.norm := by
  have h1 := norm_nonneg x
  have h2 : x.norm ≠ 0 := fun h => hx ((norm_eq_zero_iff x).mp h)
  omega

private lemma norm_conj (x : EQuat) : x.conj.norm = x.norm := by
  simp only [norm, conj, Eis.norm_conj, Eis.norm_neg]

private lemma norm_ofInt (n : ℤ) : (ofInt n).norm = n * n := by
  simp [norm, ofInt, Eis.norm_ofInt, Zero.zero, Eis.zero, Eis.norm]

private lemma norm_mul (x y : EQuat) : (x * y).norm = x.norm * y.norm := by
  change (x.u * y.u - x.v * y.v.conj).norm + (x.u * y.v + x.v * y.u.conj).norm =
    (x.u.norm + x.v.norm) * (y.u.norm + y.v.norm)
  rw [Eis.norm_sub_eq, Eis.norm_add_eq]
  simp only [Eis.norm_mul, Eis.norm_conj, Eis.conj_mul, Eis.conj_conj]
  have htr : ((x.u * y.u) * (x.v.conj * y.v)).trace = ((x.u * y.v) * (x.v.conj * y.u)).trace := by
    congr 1; ring
  rw [htr]; ring

private lemma exists_right_div_rem (x y : EQuat) (hy : y ≠ 0) :
    ∃ q r : EQuat, x = q * y + r ∧ r.norm < y.norm := by
  have hd : 0 < y.norm := norm_pos_of_ne_zero hy
  let prod := x * y.conj
  obtain ⟨qu, hqu⟩ := Eis.round_div prod.u y.norm hd
  obtain ⟨qv, hqv⟩ := Eis.round_div prod.v y.norm hd
  let q : EQuat := ⟨qu, qv⟩
  let r : EQuat := x - q * y
  refine ⟨q, r, ?_, ?_⟩
  · apply EQuat.ext <;> simp only [r, add_u, add_v, sub_u, sub_v] <;> ring
  · have hr_mul : r * y.conj = prod - ofInt y.norm * q := by
      simp only [r, prod, qright_sub_distrib, qmul_assoc, mul_conj, mul_ofInt]
    have hnorm_rm : (r * y.conj).norm =
        (prod.u - Eis.ofInt y.norm * qu).norm + (prod.v - Eis.ofInt y.norm * qv).norm := by
      rw [hr_mul, ofInt_mul]
      rfl
    have h1 : 3 * (r.norm * y.norm) ≤ 2 * (y.norm * y.norm) := by
      have h2 : (r * y.conj).norm = r.norm * y.norm := by rw [norm_mul, norm_conj]
      rw [← h2, hnorm_rm]
      linarith
    nlinarith

private lemma exists_left_div_rem (x y : EQuat) (hy : y ≠ 0) :
    ∃ q r : EQuat, x = y * q + r ∧ r.norm < y.norm := by
  have hd : 0 < y.norm := norm_pos_of_ne_zero hy
  let prod := y.conj * x
  obtain ⟨qu, hqu⟩ := Eis.round_div prod.u y.norm hd
  obtain ⟨qv, hqv⟩ := Eis.round_div prod.v y.norm hd
  let q : EQuat := ⟨qu, qv⟩
  let r : EQuat := x - y * q
  refine ⟨q, r, ?_, ?_⟩
  · apply EQuat.ext <;> simp only [r, add_u, add_v, sub_u, sub_v] <;> ring
  · have hr_mul : y.conj * r = prod - ofInt y.norm * q := by
      simp only [r, prod, qleft_sub_distrib, ← qmul_assoc, conj_mul_self]
    have hnorm_rm : (y.conj * r).norm =
        (prod.u - Eis.ofInt y.norm * qu).norm + (prod.v - Eis.ofInt y.norm * qv).norm := by
      rw [hr_mul, ofInt_mul]
      rfl
    have h1 : 3 * (y.norm * r.norm) ≤ 2 * (y.norm * y.norm) := by
      have h2 : (y.conj * r).norm = y.norm * r.norm := by rw [norm_mul, norm_conj]
      rw [← h2, hnorm_rm]
      linarith
    nlinarith

private lemma exists_rgcd_aux (n : ℕ) :
    ∀ a b : EQuat, b.norm.toNat = n →
      ∃ g c1 c2 x y : EQuat, a = c1 * g ∧ b = c2 * g ∧ x * a + y * b = g := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a b hb
    by_cases hb0 : b = 0
    · subst hb0
      exact ⟨a, 1, 0, 1, 0, (qone_mul a).symm, (qzero_mul a).symm, by
        rw [qone_mul, qzero_mul]; apply EQuat.ext <;> simp⟩
    · obtain ⟨q, r, hdiv, hlt⟩ := exists_right_div_rem a b hb0
      have hr0 := norm_nonneg r
      have hlt_nat : r.norm.toNat < n := by omega
      obtain ⟨g, c1, c2, x, y, hbg, hrg, hbez⟩ := ih r.norm.toNat hlt_nat b r rfl
      refine ⟨g, q * c1 + c2, c1, y, x - y * q, ?_, hbg, ?_⟩
      · rw [hdiv, hbg, hrg, qright_distrib, qmul_assoc]
      · have hr_eq : r = a - q * b := by
          rw [hdiv]; apply EQuat.ext <;> simp only [add_u, add_v, sub_u, sub_v] <;> ring
        rw [← hbez, hr_eq, qleft_sub_distrib, qright_sub_distrib, qmul_assoc]
        apply EQuat.ext <;> simp only [add_u, add_v, sub_u, sub_v] <;> ring

private lemma exists_rgcd (a b : EQuat) :
    ∃ g c1 c2 x y : EQuat, a = c1 * g ∧ b = c2 * g ∧ x * a + y * b = g :=
  exists_rgcd_aux b.norm.toNat a b rfl

private lemma exists_lgcd_aux (n : ℕ) :
    ∀ a b : EQuat, b.norm.toNat = n →
      ∃ g c1 c2 x y : EQuat, a = g * c1 ∧ b = g * c2 ∧ a * x + b * y = g := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a b hb
    by_cases hb0 : b = 0
    · subst hb0
      exact ⟨a, 1, 0, 1, 0, (qmul_one a).symm, (qmul_zero a).symm, by
        rw [qmul_one, qzero_mul]; apply EQuat.ext <;> simp⟩
    · obtain ⟨q, r, hdiv, hlt⟩ := exists_left_div_rem a b hb0
      have hr0 := norm_nonneg r
      have hlt_nat : r.norm.toNat < n := by omega
      obtain ⟨g, c1, c2, x, y, hbg, hrg, hbez⟩ := ih r.norm.toNat hlt_nat b r rfl
      refine ⟨g, c1 * q + c2, c1, y, x - q * y, ?_, hbg, ?_⟩
      · rw [hdiv, hbg, hrg, qleft_distrib, qmul_assoc]
      · have hr_eq : r = a - b * q := by
          rw [hdiv]; apply EQuat.ext <;> simp only [add_u, add_v, sub_u, sub_v] <;> ring
        rw [← hbez, hr_eq, qright_sub_distrib, qleft_sub_distrib, qmul_assoc]
        apply EQuat.ext <;> simp only [add_u, add_v, sub_u, sub_v] <;> ring

private lemma exists_lgcd (a b : EQuat) :
    ∃ g c1 c2 x y : EQuat, a = g * c1 ∧ b = g * c2 ∧ a * x + b * y = g :=
  exists_lgcd_aux b.norm.toNat a b rfl

private def LeftUnimod (q : EQuat) : Prop := Eis.Unimod q.u q.v

private def NotRightAssoc (a b : EQuat) : Prop :=
  ∀ w : EQuat, w.norm = 1 → b ≠ a * w

private lemma lgcd_one_of_not_right_assoc {p : ℕ} (hp : Nat.Prime p) {a b : EQuat}
    (ha : a.norm = p) (hb : b.norm = p) (hnr : NotRightAssoc a b) :
    ∃ x y : EQuat, a * x + b * y = 1 := by
  obtain ⟨g, c1, c2, x, y, hag, hbg, hbez⟩ := exists_lgcd a b
  have hgn_pos : 0 < g.norm := by
    have hne : g ≠ 0 := by
      intro h0; subst h0; rw [qzero_mul] at hag; subst hag
      have : (0 : ℤ) = (p : ℤ) := ha
      have := hp.pos; omega
    exact norm_pos_of_ne_zero hne
  have hdvd : g.norm ∣ (p : ℤ) := by
    refine ⟨c1.norm, ?_⟩
    rw [← ha, hag, norm_mul]
  have hdvd_nat : g.norm.toNat ∣ p := by
    rcases hdvd with ⟨k, hk⟩
    have hk0 : 0 ≤ k := by nlinarith
    refine ⟨k.toNat, ?_⟩
    have hcast : ((g.norm.toNat * k.toNat : ℕ) : ℤ) = (p : ℤ) := by
      rw [Nat.cast_mul, Int.toNat_of_nonneg (le_of_lt hgn_pos), Int.toNat_of_nonneg hk0]
      linarith
    exact_mod_cast hcast.symm
  rcases hp.eq_one_or_self_of_dvd g.norm.toNat hdvd_nat with h1 | hself
  · have hgn1 : g.norm = 1 := by omega
    refine ⟨x * g.conj, y * g.conj, ?_⟩
    calc
      a * (x * g.conj) + b * (y * g.conj) = (a * x + b * y) * g.conj := by
        rw [← qmul_assoc, ← qmul_assoc, qright_distrib]
      _ = g * g.conj := by rw [hbez]
      _ = ofInt 1 := by rw [mul_conj, hgn1]
      _ = 1 := rfl
  · exfalso
    have hgnp : g.norm = p := by omega
    have hc1n : c1.norm = 1 := by
      have h := congrArg norm hag; rw [ha, norm_mul, hgnp] at h
      have := hp.pos; nlinarith
    have hc2n : c2.norm = 1 := by
      have h := congrArg norm hbg; rw [hb, norm_mul, hgnp] at h
      have := hp.pos; nlinarith
    have hwn : (c1.conj * c2).norm = 1 := by
      rw [norm_mul, norm_conj, hc1n, hc2n, mul_one]
    apply hnr (c1.conj * c2) hwn
    calc
      b = g * c2 := hbg
      _ = g * (ofInt 1 * c2) := by rw [show ofInt 1 = 1 from rfl, qone_mul]
      _ = g * ((c1 * c1.conj) * c2) := by rw [mul_conj, hc1n]
      _ = (g * c1) * (c1.conj * c2) := by rw [qmul_assoc, qmul_assoc]
      _ = a * (c1.conj * c2) := by rw [← hag]

private lemma common_left_eis_dvd_prime {p : ℕ} {q α : EQuat} (hq : LeftUnimod q)
    (hα : α.norm = p) {d : Eis} (hdu : d ∣ (q * α).u) (hdv : d ∣ (q * α).v) :
    d ∣ Eis.ofInt p := by
  rcases hdu with ⟨ru, hru⟩
  rcases hdv with ⟨rv, hrv⟩
  have hqa : q * α = ofEis d * ⟨ru, rv⟩ := by
    rw [ofEis_mul]; apply EQuat.ext <;> simp [hru, hrv]
  have hmul : q * (α * α.conj) = ofEis d * (⟨ru, rv⟩ * α.conj) := by
    rw [← qmul_assoc, hqa, qmul_assoc]
  rw [mul_conj, hα, mul_ofInt, ofInt_mul, ofEis_mul] at hmul
  have h1 : d ∣ Eis.ofInt p * q.u := ⟨(⟨ru, rv⟩ * α.conj).u, by
    have := congrArg EQuat.u hmul; simpa using this⟩
  have h2 : d ∣ Eis.ofInt p * q.v := ⟨(⟨ru, rv⟩ * α.conj).v, by
    have := congrArg EQuat.v hmul; simpa using this⟩
  rcases hq with ⟨s, t, hst⟩
  have h3 : d ∣ s * (Eis.ofInt p * q.u) + t * (Eis.ofInt p * q.v) :=
    dvd_add (dvd_mul_of_dvd_right h1 s) (dvd_mul_of_dvd_right h2 t)
  have h4 : s * (Eis.ofInt p * q.u) + t * (Eis.ofInt p * q.v) = Eis.ofInt p := by
    calc
      s * (Eis.ofInt p * q.u) + t * (Eis.ofInt p * q.v)
          = Eis.ofInt p * (s * q.u + t * q.v) := by ring
      _ = Eis.ofInt p * 1 := by rw [hst]
      _ = Eis.ofInt p := mul_one _
  rwa [h4] at h3

private lemma common_left_eis_unimod_of_not_right_assoc {p : ℕ} (hp : Nat.Prime p)
    {q α₁ α₂ : EQuat} (hq : LeftUnimod q) (h1 : α₁.norm = p) (h2 : α₂.norm = p)
    (hnr : NotRightAssoc α₁ α₂) {d₁ d₂ : Eis}
    (h1u : d₁ ∣ (q * α₁).u) (h1v : d₁ ∣ (q * α₁).v)
    (h2u : d₂ ∣ (q * α₂).u) (h2v : d₂ ∣ (q * α₂).v) :
    Eis.Unimod d₁ d₂ := by
  apply Eis.unimod_of_common_dvd_unit
  intro d hd1 hd2
  obtain ⟨x, y, hxy⟩ := lgcd_one_of_not_right_assoc hp h1 h2 hnr
  rcases dvd_trans hd1 h1u with ⟨r1u, hr1u⟩
  rcases dvd_trans hd1 h1v with ⟨r1v, hr1v⟩
  rcases dvd_trans hd2 h2u with ⟨r2u, hr2u⟩
  rcases dvd_trans hd2 h2v with ⟨r2v, hr2v⟩
  have hqa1 : q * α₁ = ofEis d * ⟨r1u, r1v⟩ := by rw [ofEis_mul]; apply EQuat.ext <;> simp [hr1u, hr1v]
  have hqa2 : q * α₂ = ofEis d * ⟨r2u, r2v⟩ := by rw [ofEis_mul]; apply EQuat.ext <;> simp [hr2u, hr2v]
  let r : EQuat := ⟨r1u, r1v⟩ * x + ⟨r2u, r2v⟩ * y
  have hqeq : q = ofEis d * r := by
    calc
      q = q * 1 := (qmul_one q).symm
      _ = q * (α₁ * x + α₂ * y) := by rw [hxy]
      _ = (q * α₁) * x + (q * α₂) * y := by rw [qleft_distrib, qmul_assoc, qmul_assoc]
      _ = ofEis d * r := by
        simp only [r]; rw [hqa1, hqa2, qleft_distrib, qmul_assoc, qmul_assoc]
  rw [ofEis_mul] at hqeq
  have hdu : d ∣ q.u := ⟨r.u, congrArg EQuat.u hqeq⟩
  have hdv : d ∣ q.v := ⟨r.v, congrArg EQuat.v hqeq⟩
  rcases hq with ⟨s, t, hst⟩
  have hd1' : d ∣ (1 : Eis) := by
    rw [← hst]
    exact dvd_add (dvd_mul_of_dvd_right hdu s) (dvd_mul_of_dvd_right hdv t)
  have hnd : d.norm ∣ 1 := by
    have h := Eis.norm_dvd_of_dvd hd1'
    have h1n : (1 : Eis).norm = 1 := rfl
    rwa [h1n] at h
  have hnn := Eis.norm_nonneg d
  have hle : d.norm ≤ 1 := Int.le_of_dvd zero_lt_one hnd
  have hne : d.norm ≠ 0 := by intro h0; rw [h0] at hnd; simp at hnd
  omega

private lemma exists_good_of_three_norm_p {p : ℕ} (hp : Nat.Prime p)
    {q α₁ α₂ α₃ : EQuat} (hq : LeftUnimod q)
    (h1 : α₁.norm = p) (h2 : α₂.norm = p) (h3 : α₃.norm = p)
    (h12 : NotRightAssoc α₁ α₂) (h13 : NotRightAssoc α₁ α₃) (h23 : NotRightAssoc α₂ α₃) :
    LeftUnimod (q * α₁) ∨ LeftUnimod (q * α₂) ∨ LeftUnimod (q * α₃) := by
  by_contra h
  push_neg at h
  rcases h with ⟨hn1, hn2, hn3⟩
  have get_div : ∀ α : EQuat, α.norm = p → ¬ LeftUnimod (q * α) →
      ∃ d : Eis, d ∣ (q * α).u ∧ d ∣ (q * α).v ∧ d ∣ Eis.ofInt p ∧ (p : ℤ) ≤ d.norm := by
    intro α hα hna
    obtain ⟨g, s, t, hgu, hgv, hbez⟩ := Eis.exists_bezout (q * α).u (q * α).v
    have hgn_ne1 : g.norm ≠ 1 := by
      intro h1'
      apply hna
      refine ⟨s * g.conj, t * g.conj, ?_⟩
      have hgc : g * g.conj = 1 := by rw [Eis.mul_conj, h1']; rfl
      calc
        s * g.conj * (q * α).u + t * g.conj * (q * α).v
            = (s * (q * α).u + t * (q * α).v) * g.conj := by ring
        _ = g * g.conj := by rw [hbez]
        _ = 1 := hgc
    have hdp : g ∣ Eis.ofInt p := common_left_eis_dvd_prime hq hα hgu hgv
    have hnd : g.norm ∣ (p : ℤ) * (p : ℤ) := by
      simpa [Eis.norm_ofInt] using Eis.norm_dvd_of_dvd hdp
    have hgn_pos : 0 < g.norm := by
      have hnn := Eis.norm_nonneg g
      have hne : g.norm ≠ 0 := by
        intro h0; rw [h0] at hnd
        have hp0 : (p : ℤ) * (p : ℤ) ≠ 0 := by have := hp.pos; positivity
        exact hp0 (zero_dvd_iff.mp hnd)
      omega
    have hnd_nat : g.norm.toNat ∣ p * p := by
      rcases hnd with ⟨k, hk⟩
      have hk0 : 0 ≤ k := by nlinarith
      refine ⟨k.toNat, ?_⟩
      have hcast : ((g.norm.toNat * k.toNat : ℕ) : ℤ) = ((p * p : ℕ) : ℤ) := by
        rw [Nat.cast_mul, Nat.cast_mul, Int.toNat_of_nonneg (le_of_lt hgn_pos),
          Int.toNat_of_nonneg hk0]
        linarith
      exact_mod_cast hcast.symm
    have hgt1 : 1 < g.norm.toNat := by omega
    have hple : p ≤ g.norm.toNat := by
      have hm := Nat.minFac_dvd g.norm.toNat
      have hmp := Nat.minFac_prime (by omega : g.norm.toNat ≠ 1)
      have hmp_dvd : g.norm.toNat.minFac ∣ p * p := dvd_trans hm hnd_nat
      have hmp_dvd_p : g.norm.toNat.minFac ∣ p :=
        (hmp.dvd_mul.mp hmp_dvd).elim id id
      have hmp_eq : g.norm.toNat.minFac = p :=
        (hp.eq_one_or_self_of_dvd _ hmp_dvd_p).resolve_left hmp.ne_one
      rw [← hmp_eq]
      exact Nat.le_of_dvd (by omega) hm
    exact ⟨g, hgu, hgv, hdp, by omega⟩
  obtain ⟨d1, h1u, h1v, h1p, h1n⟩ := get_div α₁ h1 hn1
  obtain ⟨d2, h2u, h2v, h2p, h2n⟩ := get_div α₂ h2 hn2
  obtain ⟨d3, h3u, h3v, h3p, h3n⟩ := get_div α₃ h3 hn3
  have hu12 := common_left_eis_unimod_of_not_right_assoc hp hq h1 h2 h12 h1u h1v h2u h2v
  have hu13 := common_left_eis_unimod_of_not_right_assoc hp hq h1 h3 h13 h1u h1v h3u h3v
  have hu23 := common_left_eis_unimod_of_not_right_assoc hp hq h2 h3 h23 h2u h2v h3u h3v
  have hd12 : d1 * d2 ∣ Eis.ofInt p := Eis.mul_dvd_of_unimod hu12 h1p h2p
  have hu12_3 : Eis.Unimod (d1 * d2) d3 := by
    rcases hu13 with ⟨s1, t1, hst1⟩
    rcases hu23 with ⟨s2, t2, hst2⟩
    refine ⟨s1 * s2, t1 * s2 * d2 + t2, ?_⟩
    calc
      s1 * s2 * (d1 * d2) + (t1 * s2 * d2 + t2) * d3
          = (s1 * d1 + t1 * d3) * (s2 * d2) + t2 * d3 := by ring
      _ = 1 * (s2 * d2) + t2 * d3 := by rw [hst1]
      _ = s2 * d2 + t2 * d3 := by ring
      _ = 1 := hst2
  have hd123 : d1 * d2 * d3 ∣ Eis.ofInt p := Eis.mul_dvd_of_unimod hu12_3 hd12 h3p
  have hnd123 : (d1.norm * d2.norm * d3.norm) ∣ (p : ℤ) * (p : ℤ) := by
    have := Eis.norm_dvd_of_dvd hd123
    simpa [Eis.norm_mul, Eis.norm_ofInt] using this
  have hpp_pos : (0 : ℤ) < (p : ℤ) * (p : ℤ) := by have := hp.pos; positivity
  have hle : d1.norm * d2.norm * d3.norm ≤ (p : ℤ) * (p : ℤ) := Int.le_of_dvd hpp_pos hnd123
  have hp2 : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp.two_le
  have h12' : (p : ℤ) * (p : ℤ) ≤ d1.norm * d2.norm := by nlinarith
  nlinarith

/-! ### Part 5: Existence of three non-right-associated norm-p quaternions -/

private lemma exists_sq_add_a_add_one_add_sq_zero {p : ℕ} (hp : Nat.Prime p)
    (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    ∃ a c : ℤ, ¬ ((p : ℤ) ∣ c) ∧ (p : ℤ) ∣ (a ^ 2 + a + 1 + c ^ 2) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
    have hle := Nat.le_of_dvd (by decide) hd
    have := hp.two_le; omega
  have h3ne : (3 : ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp h
    have hle := Nat.le_of_dvd (by decide) hd
    have := hp.two_le; omega
  have finish : ∀ a c : ZMod p, c ≠ 0 → a ^ 2 + a + 1 + c ^ 2 = 0 →
      ∃ A C : ℤ, ¬ ((p : ℤ) ∣ C) ∧ (p : ℤ) ∣ (A ^ 2 + A + 1 + C ^ 2) := by
    intro a c hc heq
    refine ⟨(a.val : ℤ), (c.val : ℤ), ?_, ?_⟩
    · intro hdvd
      have hdvd_nat : p ∣ c.val := Int.ofNat_dvd.mp hdvd
      have h0 : (c.val : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff c.val p).mpr hdvd_nat
      rw [ZMod.natCast_zmod_val] at h0
      exact hc h0
    · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
      push_cast
      simpa only [ZMod.natCast_zmod_val] using heq
  by_cases hroot : ∃ a : ZMod p, a ^ 2 + a + 1 = 0
  · rcases hroot with ⟨a, ha⟩
    let c : ZMod p := (2 * a + 1) / 2
    let a' : ZMod p := -1 / 2
    have h4 : (2 * a + 1) ^ 2 = -3 := by
      have : (2 * a + 1) ^ 2 = 4 * (a ^ 2 + a + 1) - 3 := by ring
      rw [this, ha]; ring
    have hcne : c ≠ 0 := by
      intro hc0
      have hnum : 2 * a + 1 = 0 := by
        have := congrArg (· * 2) hc0
        simpa [c, div_mul_cancel₀ _ h2ne] using this
      rw [hnum] at h4
      have : (3 : ZMod p) = 0 := by linear_combination h4
      exact h3ne this
    have heq : a' ^ 2 + a' + 1 + c ^ 2 = 0 := by
      have hmul : (a' ^ 2 + a' + 1 + c ^ 2) * 4 = 0 := by
        have h1 : a' * 2 = -1 := div_mul_cancel₀ _ h2ne
        have h2 : c * 2 = 2 * a + 1 := div_mul_cancel₀ _ h2ne
        calc
          (a' ^ 2 + a' + 1 + c ^ 2) * 4
              = (a' * 2) ^ 2 + 2 * (a' * 2) + 4 + (c * 2) ^ 2 := by ring
          _ = (-1) ^ 2 + 2 * (-1) + 4 + (2 * a + 1) ^ 2 := by rw [h1, h2]
          _ = 3 + (-3) := by rw [h4]; ring
          _ = 0 := by ring
      have h4ne : (4 : ZMod p) ≠ 0 := by
        have : (4 : ZMod p) = 2 * 2 := by ring
        rw [this]; exact mul_ne_zero h2ne h2ne
      exact (mul_eq_zero.mp hmul).resolve_right h4ne
    exact finish a' c hcne heq
  · push_neg at hroot
    let f : ZMod p → ZMod p := fun x => x ^ 2 + x + 1
    let g : ZMod p → ZMod p := fun y => -y ^ 2
    let S1 : Finset (ZMod p) := Finset.univ.image f
    let S2 : Finset (ZMod p) := (Finset.univ.erase 0).image g
    let U : Finset (ZMod p) := Finset.univ.erase 0
    have hS1sub : S1 ⊆ U := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨a, _, rfl⟩
      exact Finset.mem_erase.mpr ⟨hroot a, Finset.mem_univ _⟩
    have hS2sub : S2 ⊆ U := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨c, hc, rfl⟩
      have hc0 : c ≠ 0 := (Finset.mem_erase.mp hc).1
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      simp only [g]
      rw [neg_ne_zero]
      exact pow_ne_zero 2 hc0
    have hcard_S1 : p + 1 ≤ 2 * S1.card := by
      let m : ZMod p := -1 / 2
      have hm2 : 2 * m = -1 := by
        calc 2 * m = (-1 / 2) * 2 := by ring
          _ = -1 := div_mul_cancel₀ _ h2ne
      have hfib : ∀ z ∈ S1, (Finset.univ.filter (fun x : ZMod p => f x = z)).card ≤
          if z = f m then 1 else 2 := by
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨x0, _, rfl⟩
        by_cases hxm : f x0 = f m
        · rw [if_pos hxm]
          have hsub : Finset.univ.filter (fun x : ZMod p => f x = f x0) ⊆ {m} := by
            intro x hx
            have hfx : f x = f m := by rw [← hxm]; exact (Finset.mem_filter.mp hx).2
            have hfac : (x - m) * (x + m + 1) = 0 := by
              simp only [f] at hfx; linear_combination hfx
            have h2m : x + m + 1 = x - m := by linear_combination hm2
            rw [h2m] at hfac
            have hxm0 : x - m = 0 := by
              rcases mul_eq_zero.mp hfac with h | h <;> exact h
            exact Finset.mem_singleton.mpr (sub_eq_zero.mp hxm0)
          exact le_trans (Finset.card_le_card hsub) (by simp)
        · rw [if_neg hxm]
          have hsub : Finset.univ.filter (fun x : ZMod p => f x = f x0) ⊆ {x0, -1 - x0} := by
            intro x hx
            have hfx : f x = f x0 := (Finset.mem_filter.mp hx).2
            have hfac : (x - x0) * (x + x0 + 1) = 0 := by
              simp only [f] at hfx; linear_combination hfx
            simp only [Finset.mem_insert, Finset.mem_singleton]
            rcases mul_eq_zero.mp hfac with h | h
            · left; exact sub_eq_zero.mp h
            · right; linear_combination h
          exact le_trans (Finset.card_le_card hsub) (Finset.card_le_two)
      have hsum := Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ) (t := S1)
        (fun x _ => Finset.mem_image_of_mem f (Finset.mem_univ x))
      have hfm_mem : f m ∈ S1 := Finset.mem_image_of_mem f (Finset.mem_univ m)
      have hle : (Finset.univ : Finset (ZMod p)).card ≤
          ∑ z ∈ S1, if z = f m then 1 else 2 := by
        rw [hsum]; exact Finset.sum_le_sum hfib
      have hsum_val : (∑ z ∈ S1, if z = f m then (1 : ℕ) else 2) + 1 = 2 * S1.card := by
        rw [Finset.sum_ite, Finset.filter_eq', if_pos hfm_mem, Finset.sum_const,
          Finset.card_singleton, smul_eq_mul, mul_one, Finset.sum_const, smul_eq_mul]
        have hfilt : (S1.filter (fun z => z ≠ f m)).card = S1.card - 1 := by
          rw [Finset.filter_ne', Finset.card_erase_of_mem hfm_mem]
        have hpos : 1 ≤ S1.card := Finset.one_le_card.mpr ⟨f m, hfm_mem⟩
        rw [hfilt]; omega
      have hcard_univ : (Finset.univ : Finset (ZMod p)).card = p := ZMod.card p
      omega
    have hcard_S2 : p - 1 ≤ 2 * S2.card := by
      have hfib : ∀ z ∈ S2, ((Finset.univ.erase 0).filter (fun y : ZMod p => g y = z)).card ≤ 2 := by
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨y0, _, rfl⟩
        have hsub : (Finset.univ.erase 0).filter (fun y : ZMod p => g y = g y0) ⊆ {y0, -y0} := by
          intro y hy
          have hgy : g y = g y0 := (Finset.mem_filter.mp hy).2
          have hfac : (y - y0) * (y + y0) = 0 := by
            simp only [g] at hgy; linear_combination -hgy
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rcases mul_eq_zero.mp hfac with h | h
          · left; exact sub_eq_zero.mp h
          · right; linear_combination h
        exact le_trans (Finset.card_le_card hsub) (Finset.card_le_two)
      have hsum := Finset.card_eq_sum_card_fiberwise (f := g) (s := Finset.univ.erase 0) (t := S2)
        (fun y hy => Finset.mem_image_of_mem g hy)
      have hle : (Finset.univ.erase (0 : ZMod p)).card ≤ ∑ _z ∈ S2, 2 := by
        rw [hsum]; exact Finset.sum_le_sum hfib
      have hcard_er : (Finset.univ.erase (0 : ZMod p)).card = p - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card p]
      simp only [Finset.sum_const, smul_eq_mul] at hle
      omega
    have hnot_disj : ¬ Disjoint S1 S2 := by
      intro hdisj
      have hunion : (S1 ∪ S2).card ≤ U.card := Finset.card_le_card (Finset.union_subset hS1sub hS2sub)
      rw [Finset.card_union_of_disjoint hdisj] at hunion
      have hcard_U : U.card = p - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card p]
      have hppos := hp.pos
      omega
    obtain ⟨z, hz1, hz2⟩ := Finset.not_disjoint_iff.mp hnot_disj
    rcases Finset.mem_image.mp hz1 with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp hz2 with ⟨c, hc, hge⟩
    have hc0 : c ≠ 0 := (Finset.mem_erase.mp hc).1
    have heq : a ^ 2 + a + 1 + c ^ 2 = 0 := by
      simp only [f, g] at hge; linear_combination -hge
    exact finish a c hc0 heq

private lemma exists_norm_p_both_nonzero {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    ∃ α : EQuat, α.norm = p ∧ α.u ≠ 0 ∧ α.v ≠ 0 := by
  obtain ⟨a, c, hpc, hdiv⟩ := exists_sq_add_a_add_one_add_sq_zero hp hp2 hp3
  let γ : EQuat := ⟨⟨a, 1⟩, ⟨c, 0⟩⟩
  obtain ⟨α, b1, b2, x, y, hγ, hp_eq, hbez⟩ := exists_rgcd γ (ofInt p)
  have hγ_norm : γ.norm = a ^ 2 + a + 1 + c ^ 2 := by
    simp only [γ, norm, Eis.norm]; ring
  have hα_pos : 0 < α.norm := by
    have hne : α ≠ 0 := by
      intro h0; subst h0; rw [qmul_zero] at hp_eq
      have := congrArg (fun q => q.u.a) hp_eq
      simp at this
      exact hp.ne_zero this
    exact norm_pos_of_ne_zero hne
  have hdvd : α.norm ∣ (p : ℤ) * (p : ℤ) := by
    refine ⟨b2.norm, ?_⟩
    have h := congrArg norm hp_eq
    rw [norm_ofInt, norm_mul] at h
    linarith
  have hdvd_nat : α.norm.toNat ∣ p * p := by
    rcases hdvd with ⟨k, hk⟩
    have hk0 : 0 ≤ k := by nlinarith
    refine ⟨k.toNat, ?_⟩
    have hcast : ((α.norm.toNat * k.toNat : ℕ) : ℤ) = ((p * p : ℕ) : ℤ) := by
      rw [Nat.cast_mul, Nat.cast_mul, Int.toNat_of_nonneg (le_of_lt hα_pos),
        Int.toNat_of_nonneg hk0]
      linarith
    exact_mod_cast hcast.symm
  have hα_ne_one : α.norm ≠ 1 := by
    intro h1
    rcases hdiv with ⟨k, hk⟩
    have h1eq : γ.conj = ofInt p * (α.conj * x * ofInt k + α.conj * y * γ.conj) := by
      calc
        γ.conj = ofInt 1 * γ.conj := by rw [show ofInt 1 = 1 from rfl, qone_mul]
        _ = (α.conj * α) * γ.conj := by rw [conj_mul_self, h1]
        _ = α.conj * (x * γ + y * ofInt p) * γ.conj := by rw [← hbez]
        _ = (α.conj * x) * (γ * γ.conj) + (α.conj * y) * (ofInt p * γ.conj) := by
          rw [qleft_distrib, qright_distrib, qmul_assoc, qmul_assoc, ← qmul_assoc α.conj x,
            ← qmul_assoc α.conj y, qmul_assoc (α.conj * y)]
        _ = (α.conj * x) * (ofInt p * ofInt k) + (α.conj * y) * (ofInt p * γ.conj) := by
          rw [mul_conj, hγ_norm, hk]
          have hpk : ofInt ((p : ℤ) * k) = ofInt p * ofInt k := by
            apply EQuat.ext <;> (simp only [ofInt_u, ofInt_v, mul_u, mul_v]; apply Eis.ext <;> simp)
          rw [hpk]
        _ = ofInt p * (α.conj * x * ofInt k + α.conj * y * γ.conj) := by
          have t1 : (α.conj * x) * (ofInt p * ofInt k) = ofInt p * (α.conj * x * ofInt k) := by
            rw [← qmul_assoc (α.conj * x) (ofInt p) (ofInt k), mul_ofInt (α.conj * x) p,
              qmul_assoc]
          have t2 : (α.conj * y) * (ofInt p * γ.conj) = ofInt p * (α.conj * y * γ.conj) := by
            rw [← qmul_assoc (α.conj * y) (ofInt p) γ.conj, mul_ofInt (α.conj * y) p, qmul_assoc]
          rw [t1, t2, ← qleft_distrib]
    rw [ofInt_mul] at h1eq
    have hb := congrArg (fun q => q.u.b) h1eq
    have hlb : γ.conj.u.b = -1 := by simp [γ]
    have hrb : (Eis.ofInt p * (α.conj * x * ofInt k + α.conj * y * γ.conj).u).b =
        (p : ℤ) * (α.conj * x * ofInt k + α.conj * y * γ.conj).u.b := by
      rw [Eis.ofInt_mul]
    rw [hlb, hrb] at hb
    have hd1 : (p : ℤ) ∣ (-1 : ℤ) := ⟨_, hb⟩
    have hle : (p : ℤ) ≤ 1 := Int.le_of_dvd (by decide) (dvd_neg.mp hd1)
    have := hp.two_le; omega
  have hα_ne_pp : α.norm ≠ (p : ℤ) * (p : ℤ) := by
    intro hpp
    have hb2n : b2.norm = 1 := by
      have h := congrArg norm hp_eq
      rw [norm_ofInt, norm_mul, hpp] at h
      have hpos : (0 : ℤ) < (p : ℤ) * (p : ℤ) := by have := hp.pos; positivity
      nlinarith
    have hα_eq : α = b2.conj * ofInt p := by
      calc
        α = ofInt 1 * α := by rw [show ofInt 1 = 1 from rfl, qone_mul]
        _ = (b2.conj * b2) * α := by rw [conj_mul_self, hb2n]
        _ = b2.conj * (b2 * α) := by rw [qmul_assoc]
        _ = b2.conj * ofInt p := by rw [← hp_eq]
    have hγ_eq : γ = ofInt p * (b1 * b2.conj) := by
      rw [hγ, hα_eq, ← qmul_assoc, mul_ofInt]
    rw [ofInt_mul] at hγ_eq
    have hb := congrArg (fun q => q.u.b) hγ_eq
    have hrb : (Eis.ofInt p * (b1 * b2.conj).u).b = (p : ℤ) * (b1 * b2.conj).u.b := by
      rw [Eis.ofInt_mul]
    rw [hrb] at hb
    have hd1 : (p : ℤ) ∣ (1 : ℤ) := ⟨_, by simpa [γ] using hb⟩
    have hle : (p : ℤ) ≤ 1 := Int.le_of_dvd (by decide) hd1
    have := hp.two_le; omega
  have hα_norm : α.norm = p := by
    have hgt1 : 1 < α.norm.toNat := by omega
    have hm := Nat.minFac_dvd α.norm.toNat
    have hmp := Nat.minFac_prime (by omega : α.norm.toNat ≠ 1)
    have hmp_p : α.norm.toNat.minFac = p :=
      (hp.eq_one_or_self_of_dvd _ ((hmp.dvd_mul.mp (dvd_trans hm hdvd_nat)).elim id id)).resolve_left
        hmp.ne_one
    rw [hmp_p] at hm
    rcases hm with ⟨k, hk⟩
    have hk_dvd : k ∣ p := by
      rcases hdvd_nat with ⟨m, hm'⟩
      refine ⟨m, ?_⟩
      have hp0 := hp.ne_zero
      nlinarith
    rcases hp.eq_one_or_self_of_dvd k hk_dvd with rfl | rfl
    · omega
    · exfalso; apply hα_ne_pp; omega
  refine ⟨α, hα_norm, ?_, ?_⟩
  · intro hu0
    have hγu : γ.u = -b1.v * α.v.conj := by
      have := congrArg EQuat.u hγ
      change γ.u = b1.u * α.u - b1.v * α.v.conj at this
      rw [hu0, mul_zero, zero_sub] at this
      simpa using this
    have hαv_norm : α.v.norm = p := by
      have : α.u.norm = 0 := by rw [hu0]; rfl
      unfold norm at hα_norm; linarith
    have hdvd_u : (p : ℤ) ∣ a ^ 2 + a + 1 := by
      have h := congrArg Eis.norm hγu
      rw [Eis.norm_mul, Eis.norm_conj, hαv_norm] at h
      have hγun : γ.u.norm = a ^ 2 + a + 1 := by simp [γ, Eis.norm]; ring
      rw [hγun] at h
      exact ⟨(-b1.v).norm, by linarith⟩
    have hdvd_c2 : (p : ℤ) ∣ c * c := by
      rcases hdiv with ⟨k1, hk1⟩
      rcases hdvd_u with ⟨k2, hk2⟩
      exact ⟨k1 - k2, by nlinarith⟩
    have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    exact hpc ((hp_int.dvd_or_dvd hdvd_c2).elim id id)
  · intro hv0
    have hγv : γ.v = b1.v * α.u.conj := by
      have := congrArg EQuat.v hγ
      change γ.v = b1.u * α.v + b1.v * α.u.conj at this
      rw [hv0, mul_zero, zero_add] at this
      exact this
    have hαu_norm : α.u.norm = p := by
      have : α.v.norm = 0 := by rw [hv0]; rfl
      unfold norm at hα_norm; linarith
    have hdvd_c2 : (p : ℤ) ∣ c * c := by
      have h := congrArg Eis.norm hγv
      rw [Eis.norm_mul, Eis.norm_conj, hαu_norm] at h
      have hγvn : γ.v.norm = c * c := by simp [γ, Eis.norm]
      rw [hγvn] at h
      exact ⟨b1.v.norm, by linarith⟩
    have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    exact hpc ((hp_int.dvd_or_dvd hdvd_c2).elim id id)

private lemma not_right_assoc_unit_left {p : ℕ} (hp : Nat.Prime p) (hp3 : p ≠ 3)
    {α : EQuat} (hα : α.norm = p) (hu : α.u ≠ 0) (hv : α.v ≠ 0)
    {ζ₁ ζ₂ : Eis} (hζ1 : ζ₁.norm = 1) (hζ2 : ζ₂.norm = 1)
    (hdiff : (ζ₁.conj * ζ₂ - (ζ₁.conj * ζ₂).conj).norm = 3) :
    NotRightAssoc (ofEis ζ₁ * α) (ofEis ζ₂ * α) := by
  intro w hw heq
  have h1 : (ofEis ζ₁ * α).conj * (ofEis ζ₂ * α) = ofInt p * w := by
    rw [heq, ← qmul_assoc, conj_mul_self, norm_mul]
    have hζ1n : (ofEis ζ₁).norm = 1 := by
      unfold norm ofEis; simp only [hζ1, show (0 : Eis).norm = 0 from rfl, add_zero]
    rw [hζ1n, one_mul, hα]
  have h2 : ((ofEis ζ₁ * α).conj * (ofEis ζ₂ * α)).v =
      α.u.conj * α.v * (ζ₁.conj * ζ₂ - (ζ₁.conj * ζ₂).conj) := by
    have hlhs : (ofEis ζ₁ * α).conj = ⟨(ζ₁ * α.u).conj, -(ζ₁ * α.v)⟩ := by
      rw [ofEis_mul]; rfl
    rw [hlhs, ofEis_mul]
    change (ζ₁ * α.u).conj * (ζ₂ * α.v) + -(ζ₁ * α.v) * (ζ₂ * α.u).conj = _
    simp only [Eis.conj_mul, Eis.conj_conj]
    ring
  have h3 : (ofInt p * w).v = Eis.ofInt p * w.v := by rw [ofInt_mul]
  have hv_eq : α.u.conj * α.v * (ζ₁.conj * ζ₂ - (ζ₁.conj * ζ₂).conj) = Eis.ofInt p * w.v := by
    rw [← h2, ← h3, h1]
  have hnorm_eq := congrArg Eis.norm hv_eq
  simp only [Eis.norm_mul, Eis.norm_conj, hdiff, Eis.norm_ofInt] at hnorm_eq
  have hdvd : (p : ℤ) ∣ α.u.norm * α.v.norm * 3 := ⟨(p : ℤ) * w.v.norm, by linarith⟩
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hun_pos : 0 < α.u.norm := Eis.norm_pos_of_ne_zero hu
  have hvn_pos : 0 < α.v.norm := Eis.norm_pos_of_ne_zero hv
  have hun_lt : α.u.norm < p := by unfold norm at hα; linarith
  have hvn_lt : α.v.norm < p := by unfold norm at hα; linarith
  rcases hp_int.dvd_or_dvd hdvd with huv | h3'
  · rcases hp_int.dvd_or_dvd huv with hu' | hv'
    · have := Int.le_of_dvd hun_pos hu'; omega
    · have := Int.le_of_dvd hvn_pos hv'; omega
  · have hle := Int.le_of_dvd (by decide) h3'
    have hne : (p : ℤ) ≠ 3 := by omega
    have hge2 : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
    have hp2 : (p : ℤ) = 2 := by omega
    rw [hp2] at h3'; omega

private lemma prime_step_odd {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    {q : EQuat} (hq : LeftUnimod q) :
    ∃ q' : EQuat, LeftUnimod q' ∧ q'.norm = q.norm * p := by
  obtain ⟨α, hα, hu, hv⟩ := exists_norm_p_both_nonzero hp hp2 hp3
  let ω := Eis.omega
  let ω2 := Eis.omega * Eis.omega
  have h1n : (1 : Eis).norm = 1 := by decide
  have hωn : ω.norm = 1 := Eis.norm_omega
  have hω2n : ω2.norm = 1 := by rw [Eis.norm_mul, Eis.norm_omega, mul_one]
  let α1 := ofEis 1 * α
  let α2 := ofEis ω * α
  let α3 := ofEis ω2 * α
  have hα1 : α1.norm = p := by
    have h0 : (ofEis 1).norm = 1 := by unfold norm ofEis; simp only [h1n, show (0 : Eis).norm = 0 from rfl, add_zero]
    rw [norm_mul, h0, one_mul, hα]
  have hα2 : α2.norm = p := by
    have h0 : (ofEis ω).norm = 1 := by unfold norm ofEis; simp only [hωn, show (0 : Eis).norm = 0 from rfl, add_zero]
    rw [norm_mul, h0, one_mul, hα]
  have hα3 : α3.norm = p := by
    have h0 : (ofEis ω2).norm = 1 := by unfold norm ofEis; simp only [hω2n, show (0 : Eis).norm = 0 from rfl, add_zero]
    rw [norm_mul, h0, one_mul, hα]
  have h12 : NotRightAssoc α1 α2 :=
    not_right_assoc_unit_left hp hp3 hα hu hv h1n hωn (by decide)
  have h13 : NotRightAssoc α1 α3 :=
    not_right_assoc_unit_left hp hp3 hα hu hv h1n hω2n (by decide)
  have h23 : NotRightAssoc α2 α3 :=
    not_right_assoc_unit_left hp hp3 hα hu hv hωn hω2n (by decide)
  rcases exists_good_of_three_norm_p hp hq hα1 hα2 hα3 h12 h13 h23 with hg | hg | hg
  · exact ⟨q * α1, hg, by rw [norm_mul, hα1]⟩
  · exact ⟨q * α2, hg, by rw [norm_mul, hα2]⟩
  · exact ⟨q * α3, hg, by rw [norm_mul, hα3]⟩

private lemma prime_step_two {q : EQuat} (hq : LeftUnimod q) :
    ∃ q' : EQuat, LeftUnimod q' ∧ q'.norm = q.norm * 2 := by
  let α1 : EQuat := ⟨1, 1⟩
  let α2 : EQuat := ⟨1, Eis.omega⟩
  let α3 : EQuat := ⟨1, Eis.omega * Eis.omega⟩
  have hα1 : α1.norm = (2 : ℕ) := by decide
  have hα2 : α2.norm = (2 : ℕ) := by decide
  have hα3 : α3.norm = (2 : ℕ) := by decide
  have hnr : ∀ ζ₁ ζ₂ : Eis, ζ₁.norm = 1 → ¬ ((4 : ℤ) ∣ (ζ₂ - ζ₁).norm) →
      NotRightAssoc ⟨1, ζ₁⟩ ⟨1, ζ₂⟩ := by
    intro ζ₁ ζ₂ hζ1 hnd w _ heq
    have hn : (⟨1, ζ₁⟩ : EQuat).norm = 2 := by
      unfold norm; dsimp only; rw [hζ1]; decide
    have h1 : (⟨1, ζ₁⟩ : EQuat).conj * ⟨1, ζ₂⟩ = ofInt 2 * w := by
      rw [heq, ← qmul_assoc, conj_mul_self, hn]
    have h2 : ((⟨1, ζ₁⟩ : EQuat).conj * ⟨1, ζ₂⟩).v = ζ₂ - ζ₁ := by
      change (1 : Eis).conj * ζ₂ + (-ζ₁) * (1 : Eis).conj = ζ₂ - ζ₁
      have : (1 : Eis).conj = 1 := by decide
      rw [this]; ring
    have h4 := congrArg EQuat.v h1
    rw [h2, ofInt_mul] at h4
    have h5 := congrArg Eis.norm h4
    rw [Eis.norm_mul, Eis.norm_ofInt] at h5
    exact hnd ⟨w.v.norm, by linarith⟩
  have h12 : NotRightAssoc α1 α2 := hnr 1 Eis.omega (by decide) (by decide)
  have h13 : NotRightAssoc α1 α3 := hnr 1 (Eis.omega * Eis.omega) (by decide) (by decide)
  have h23 : NotRightAssoc α2 α3 := hnr Eis.omega (Eis.omega * Eis.omega) (by decide) (by decide)
  rcases exists_good_of_three_norm_p Nat.prime_two hq hα1 hα2 hα3 h12 h13 h23 with hg | hg | hg
  · exact ⟨q * α1, hg, by rw [norm_mul, hα1]; ring⟩
  · exact ⟨q * α2, hg, by rw [norm_mul, hα2]; ring⟩
  · exact ⟨q * α3, hg, by rw [norm_mul, hα3]; ring⟩

private lemma two_step_ne {q : EQuat} (hq : LeftUnimod q) (hq2 : 2 ≤ q.norm) :
    ∃ q' : EQuat, LeftUnimod q' ∧ q'.norm = q.norm * 2 ∧ q'.u.norm ≠ q'.v.norm := by
  let α1 : EQuat := ⟨1, 1⟩
  let α2 : EQuat := ⟨1, Eis.omega⟩
  let α3 : EQuat := ⟨1, Eis.omega * Eis.omega⟩
  have hα1 : α1.norm = (2 : ℕ) := by decide
  have hα2 : α2.norm = (2 : ℕ) := by decide
  have hα3 : α3.norm = (2 : ℕ) := by decide
  have hnr : ∀ ζ₁ ζ₂ : Eis, ζ₁.norm = 1 → ¬ ((4 : ℤ) ∣ (ζ₂ - ζ₁).norm) →
      NotRightAssoc ⟨1, ζ₁⟩ ⟨1, ζ₂⟩ := by
    intro ζ₁ ζ₂ hζ1 hnd w _ heq
    have hn : (⟨1, ζ₁⟩ : EQuat).norm = 2 := by
      unfold norm; dsimp only; rw [hζ1]; decide
    have h1 : (⟨1, ζ₁⟩ : EQuat).conj * ⟨1, ζ₂⟩ = ofInt 2 * w := by
      rw [heq, ← qmul_assoc, conj_mul_self, hn]
    have h2 : ((⟨1, ζ₁⟩ : EQuat).conj * ⟨1, ζ₂⟩).v = ζ₂ - ζ₁ := by
      change (1 : Eis).conj * ζ₂ + (-ζ₁) * (1 : Eis).conj = ζ₂ - ζ₁
      have : (1 : Eis).conj = 1 := by decide
      rw [this]; ring
    have h4 := congrArg EQuat.v h1
    rw [h2, ofInt_mul] at h4
    have h5 := congrArg Eis.norm h4
    rw [Eis.norm_mul, Eis.norm_ofInt] at h5
    exact hnd ⟨w.v.norm, by linarith⟩
  have h12 : NotRightAssoc α1 α2 := hnr 1 Eis.omega (by decide) (by decide)
  have h13 : NotRightAssoc α1 α3 := hnr 1 (Eis.omega * Eis.omega) (by decide) (by decide)
  have h23 : NotRightAssoc α2 α3 := hnr Eis.omega (Eis.omega * Eis.omega) (by decide) (by decide)
  -- At most ONE of α1, α2, α3 can fail LeftUnimod!
  have at_most_one_bad : ∀ β₁ β₂ : EQuat, β₁.norm = (2 : ℕ) → β₂.norm = (2 : ℕ) →
      NotRightAssoc β₁ β₂ → LeftUnimod (q * β₁) ∨ LeftUnimod (q * β₂) := by
    intro β₁ β₂ hb1 hb2 hbnr
    by_contra h
    push_neg at h
    rcases h with ⟨hn1, hn2⟩
    have get_div4 : ∀ β : EQuat, β.norm = (2 : ℕ) → ¬ LeftUnimod (q * β) →
        ∃ d : Eis, d ∣ (q * β).u ∧ d ∣ (q * β).v ∧ d ∣ Eis.ofInt 2 ∧ d.norm = 4 := by
      intro β hβ hnb
      obtain ⟨g, s, t, hgu, hgv, hbez⟩ := Eis.exists_bezout (q * β).u (q * β).v
      have hgn_ne1 : g.norm ≠ 1 := by
        intro h1'
        apply hnb
        refine ⟨s * g.conj, t * g.conj, ?_⟩
        have hgc : g * g.conj = 1 := by rw [Eis.mul_conj, h1']; rfl
        calc
          s * g.conj * (q * β).u + t * g.conj * (q * β).v
              = (s * (q * β).u + t * (q * β).v) * g.conj := by ring
          _ = g * g.conj := by rw [hbez]
          _ = 1 := hgc
      have hd2 : g ∣ Eis.ofInt 2 := common_left_eis_dvd_prime hq hβ hgu hgv
      have hnd : g.norm ∣ 4 := by
        simpa [Eis.norm_ofInt] using Eis.norm_dvd_of_dvd hd2
      have hnn := Eis.norm_nonneg g
      have hle : g.norm ≤ 4 := Int.le_of_dvd (by decide) hnd
      have hne0 : g.norm ≠ 0 := by intro h0; rw [h0] at hnd; simp at hnd
      have hne2 : g.norm ≠ 2 := Eis.norm_ne_two g
      have hne3 : g.norm ≠ 3 := by intro h3; rw [h3] at hnd; norm_num at hnd
      exact ⟨g, hgu, hgv, hd2, by omega⟩
    obtain ⟨d1, h1u, h1v, h1p, h1n⟩ := get_div4 β₁ hb1 hn1
    obtain ⟨d2, h2u, h2v, h2p, h2n⟩ := get_div4 β₂ hb2 hn2
    have hu12 := common_left_eis_unimod_of_not_right_assoc Nat.prime_two hq hb1 hb2 hbnr
      h1u h1v h2u h2v
    have hd12 : d1 * d2 ∣ Eis.ofInt 2 := Eis.mul_dvd_of_unimod hu12 h1p h2p
    have hnd12 : d1.norm * d2.norm ∣ 4 := by
      simpa [Eis.norm_mul, Eis.norm_ofInt] using Eis.norm_dvd_of_dvd hd12
    rw [h1n, h2n] at hnd12
    norm_num at hnd12
  -- Show q.u ≠ 0 and q.v ≠ 0 (since q is LeftUnimod and norm q ≥ 2)
  have hu_ne : q.u ≠ 0 := by
    intro hu0
    rcases hq with ⟨s, t, hst⟩
    rw [hu0, mul_zero, zero_add] at hst
    have h := congrArg Eis.norm hst
    rw [Eis.norm_mul] at h
    have hn1 := Eis.norm_nonneg t
    have hn2 := Eis.norm_nonneg q.v
    change t.norm * q.v.norm = 1 at h
    have hp1 : 1 ≤ t.norm := by
      by_contra hlt; have : t.norm = 0 := by omega
      rw [this, zero_mul] at h; omega
    have hp2 : 1 ≤ q.v.norm := by
      by_contra hlt; have : q.v.norm = 0 := by omega
      rw [this, mul_zero] at h; omega
    have hvn : q.v.norm = 1 := by nlinarith
    have hun : q.u.norm = 0 := by rw [hu0]; rfl
    unfold norm at hq2; omega
  have hv_ne : q.v ≠ 0 := by
    intro hv0
    rcases hq with ⟨s, t, hst⟩
    rw [hv0, mul_zero, add_zero] at hst
    have h := congrArg Eis.norm hst
    rw [Eis.norm_mul] at h
    have hn1 := Eis.norm_nonneg s
    have hn2 := Eis.norm_nonneg q.u
    change s.norm * q.u.norm = 1 at h
    have hp1 : 1 ≤ s.norm := by
      by_contra hlt; have : s.norm = 0 := by omega
      rw [this, zero_mul] at h; omega
    have hp2 : 1 ≤ q.u.norm := by
      by_contra hlt; have : q.u.norm = 0 := by omega
      rw [this, mul_zero] at h; omega
    have hun : q.u.norm = 1 := by nlinarith
    have hvn : q.v.norm = 0 := by rw [hv0]; rfl
    unfold norm at hq2; omega
  -- Compute z-difference for q * ⟨1, ζ⟩:
  have hdiff_z : ∀ ζ : Eis, ζ.norm = 1 →
      (q * ⟨1, ζ⟩).u.norm - (q * ⟨1, ζ⟩).v.norm = -2 * (q.u * q.v.conj * ζ).trace := by
    intro ζ hζ
    change (q.u * 1 - q.v * ζ.conj).norm - (q.u * ζ + q.v * (1 : Eis).conj).norm = _
    have h1c : (1 : Eis).conj = 1 := by decide
    rw [h1c, mul_one, mul_one, Eis.norm_sub_eq, Eis.norm_add_eq]
    simp only [Eis.norm_mul, Eis.norm_conj, hζ, mul_one, Eis.conj_mul, Eis.conj_conj]
    have ht1 : (q.u * (q.v.conj * ζ)).trace = (q.u * q.v.conj * ζ).trace := by
      congr 1; ring
    have ht2 : (q.u * ζ * q.v.conj).trace = (q.u * q.v.conj * ζ).trace := by
      congr 1; ring
    rw [ht1, ht2]; ring
  let w : Eis := q.u * q.v.conj
  have hw_ne : w ≠ 0 := by
    intro h0
    have hn := congrArg Eis.norm h0
    rw [Eis.norm_mul, Eis.norm_conj] at hn
    have hpu := Eis.norm_pos_of_ne_zero hu_ne
    have hpv := Eis.norm_pos_of_ne_zero hv_ne
    change q.u.norm * q.v.norm = 0 at hn
    nlinarith
  have hw_ab : w.a ≠ 0 ∨ w.b ≠ 0 := by
    by_contra h; push_neg at h
    exact hw_ne (by apply Eis.ext <;> simp [h.1, h.2, Zero.zero, Eis.zero])
  have ht1 : (w * 1).trace = 2 * w.a + w.b := by
    rw [mul_one]; rfl
  have ht2 : (w * Eis.omega).trace = w.a - w.b := by
    change (Eis.mul w Eis.omega).trace = w.a - w.b
    simp only [Eis.mul, Eis.omega, Eis.trace]; ring
  have ht3 : (w * (Eis.omega * Eis.omega)).trace = -w.a - 2 * w.b := by
    have hw2 : Eis.omega * Eis.omega = ⟨-1, 1⟩ := by apply Eis.ext <;> decide
    rw [hw2]
    change (Eis.mul w ⟨-1, 1⟩).trace = -w.a - 2 * w.b
    simp only [Eis.mul, Eis.trace]; ring
  have hne1 : (q * α1).u.norm = (q * α1).v.norm → 2 * w.a + w.b = 0 := by
    intro h; have hz := hdiff_z 1 (by decide); rw [h, sub_self, ht1] at hz; omega
  have hne2 : (q * α2).u.norm = (q * α2).v.norm → w.a - w.b = 0 := by
    intro h; have hz := hdiff_z Eis.omega Eis.norm_omega; rw [h, sub_self, ht2] at hz; omega
  have hne3 : (q * α3).u.norm = (q * α3).v.norm → -w.a - 2 * w.b = 0 := by
    intro h
    have hz := hdiff_z (Eis.omega * Eis.omega) (by rw [Eis.norm_mul, Eis.norm_omega, mul_one])
    rw [h, sub_self, ht3] at hz; omega
  -- Now pick among α1, α2, α3!
  by_cases h1 : LeftUnimod (q * α1) ∧ (q * α1).u.norm ≠ (q * α1).v.norm
  · exact ⟨q * α1, h1.1, by rw [norm_mul, hα1]; ring, h1.2⟩
  · by_cases h2 : LeftUnimod (q * α2) ∧ (q * α2).u.norm ≠ (q * α2).v.norm
    · exact ⟨q * α2, h2.1, by rw [norm_mul, hα2]; ring, h2.2⟩
    · by_cases h3 : LeftUnimod (q * α3) ∧ (q * α3).u.norm ≠ (q * α3).v.norm
      · exact ⟨q * α3, h3.1, by rw [norm_mul, hα3]; ring, h3.2⟩
      · exfalso
        -- At least two of α1, α2, α3 are LeftUnimod, so those two must both have u.norm = v.norm!
        rcases at_most_one_bad α1 α2 hα1 hα2 h12 with hu1 | hu2
        · have heq1 : (q * α1).u.norm = (q * α1).v.norm := by
            by_contra hne; exact h1 ⟨hu1, hne⟩
          rcases at_most_one_bad α2 α3 hα2 hα3 h23 with hu2' | hu3'
          · have heq2 : (q * α2).u.norm = (q * α2).v.norm := by
              by_contra hne; exact h2 ⟨hu2', hne⟩
            have := hne1 heq1; have := hne2 heq2; omega
          · have heq3 : (q * α3).u.norm = (q * α3).v.norm := by
              by_contra hne; exact h3 ⟨hu3', hne⟩
            have := hne1 heq1; have := hne3 heq3; omega
        · have heq2 : (q * α2).u.norm = (q * α2).v.norm := by
            by_contra hne; exact h2 ⟨hu2, hne⟩
          rcases at_most_one_bad α1 α3 hα1 hα3 h13 with hu1' | hu3'
          · have heq1 : (q * α1).u.norm = (q * α1).v.norm := by
              by_contra hne; exact h1 ⟨hu1', hne⟩
            have := hne1 heq1; have := hne2 heq2; omega
          · have heq3 : (q * α3).u.norm = (q * α3).v.norm := by
              by_contra hne; exact h3 ⟨hu3', hne⟩
            have := hne2 heq2; have := hne3 heq3; omega

private lemma exists_leftUnimod_of_coprime_three :
    ∀ m : ℕ, 1 ≤ m → ¬ (3 ∣ m) → ∃ q : EQuat, LeftUnimod q ∧ q.norm = m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm1 hm3
    by_cases h1 : m = 1
    · subst h1
      exact ⟨1, ⟨1, 0, by simp [one_u, one_v]⟩, by decide⟩
    · let p := m.minFac
      have hp : Nat.Prime p := Nat.minFac_prime h1
      have hpdvd : p ∣ m := Nat.minFac_dvd m
      have hp3 : p ≠ 3 := fun h => hm3 (h ▸ hpdvd)
      set m' := m / p
      have hm_eq : m' * p = m := Nat.div_mul_cancel hpdvd
      have hm'1 : 1 ≤ m' := by
        by_contra h
        have hm'0 : m' = 0 := Nat.lt_one_iff.mp (Nat.lt_of_not_le h)
        rw [hm'0, zero_mul] at hm_eq
        omega
      have hm'lt : m' < m := by
        have := hp.two_le; nlinarith
      have hm'3 : ¬ (3 ∣ m') := fun h => hm3 (dvd_trans h ⟨p, hm_eq.symm⟩)
      obtain ⟨q0, hq0, hq0n⟩ := ih m' hm'lt hm'1 hm'3
      by_cases hp2 : p = 2
      · obtain ⟨q', hq', hq'n⟩ := prime_step_two hq0
        refine ⟨q', hq', ?_⟩
        rw [hq'n, hq0n, ← hm_eq, hp2]; push_cast; ring
      · obtain ⟨q', hq', hq'n⟩ := prime_step_odd hp hp2 hp3 hq0
        refine ⟨q', hq', ?_⟩
        rw [hq'n, hq0n, ← hm_eq]; push_cast; ring

private lemma exists_leftUnimod_ne (m : ℕ) (hm1 : 1 ≤ m) (hm3 : ¬ (3 ∣ m)) (hm2 : m ≠ 2) :
    ∃ q : EQuat, LeftUnimod q ∧ q.norm = m ∧ q.u.norm ≠ q.v.norm := by
  rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hk2 : 2 ≤ k := by omega
    have hk3 : ¬ (3 ∣ k) := fun h => hm3 (by rcases h with ⟨t, rfl⟩; exact ⟨2 * t, by omega⟩)
    obtain ⟨q0, hq0, hq0n⟩ := exists_leftUnimod_of_coprime_three k (by omega) hk3
    have hq0ge2 : 2 ≤ q0.norm := by omega
    obtain ⟨q', hq', hq'n, hne⟩ := two_step_ne hq0 hq0ge2
    exact ⟨q', hq', by rw [hq'n, hq0n, hk]; push_cast; ring, hne⟩
  · obtain ⟨q, hq, hqn⟩ := exists_leftUnimod_of_coprime_three m hm1 hm3
    refine ⟨q, hq, hqn, ?_⟩
    intro heq
    unfold norm at hqn
    rw [heq] at hqn
    omega

end EQuat

private lemma reverse_dir (b : ℤ) (hb_pos : 0 < b) (hb_ne3 : b ≠ 3)
    (hb_mod : b % 3 = 0 ∨ b % 3 = 2) : occursOffPlane b := by
  have hb2 : 2 ≤ b := by omega
  let m : ℕ := (b - 1).toNat
  have hm_eq : (m : ℤ) + 1 = b := by omega
  have hm1 : 1 ≤ m := by omega
  have hm2 : m ≠ 2 := by omega
  have hm3 : ¬ (3 ∣ m) := by
    intro h; rcases h with ⟨k, hk⟩
    have : (m : ℤ) = 3 * (k : ℤ) := by exact_mod_cast hk
    omega
  obtain ⟨q, hq, hqn, hne⟩ := EQuat.exists_leftUnimod_ne m hm1 hm3 hm2
  have hocc := occursOffPlane_of_unimod hq hne
  have hbn : q.u.norm + q.v.norm + 1 = b := by
    change q.norm + 1 = b
    rw [hqn, hm_eq]
  rwa [hbn] at hocc

private theorem main_proof : ∀ b : ℤ, occursOffPlane b ↔
    0 < b ∧ b ≠ 3 ∧ (b % 3 = 0 ∨ b % 3 = 2) := by
  intro b
  constructor
  · exact forward_dir b
  · rintro ⟨h1, h2, h3⟩
    exact reverse_dir b h1 h2 h3

end OMA.S_oeis_a046160

theorem OMA.solution : type_of% @OMA.S_oeis_a046160.main :=
  OMA.S_oeis_a046160.main_proof


