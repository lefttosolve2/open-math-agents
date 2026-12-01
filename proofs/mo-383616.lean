import OMAStatements.S_mo_383616
import Mathlib

/-!
Disproof for mo-383616.
Take `E = ℝ` and the reflections at `0`, `1` and `√2`. They generate `G = ℤ² ⋊ C₂` (affine
maps `x ↦ ±x + t`), which is not a Coxeter group. Given a Coxeter system on `G`:
* the parity homomorphism (all simple reflections to `-1`) shows that no simple reflection is
  trivial, so each simple reflection is a point reflection `x ↦ -x + tᵢ`;
* `sᵢ sⱼ` is the translation by `tᵢ - tⱼ`, of infinite order when `tᵢ ≠ tⱼ`, so `M i j = 0` then;
* if three of the `tᵢ` are distinct, the lift to `S₃` sending the three classes to three
  different transpositions separates `sᵢ sⱼ` and `sᵢ sₖ`, which commute in `G`;
* otherwise all `tᵢ` lie in `{a, b}`, every element of `G` is `x ↦ x + n(a - b)` or
  `x ↦ -x + a + n(a - b)`, and the translations by `2` and `2√2` in `G` force `√2 ∈ ℚ`.
-/

open OMA.S_mo_383616

namespace OMA.P_mo_383616

/-- The reflection of `ℝ` at the point `p`. -/
def rf (p : ℝ) : Equiv.Perm ℝ :=
  ⟨fun x => 2 * p - x, fun x => 2 * p - x, fun x => by ring, fun x => by ring⟩

@[simp] lemma refl_apply (p x : ℝ) : rf p x = 2 * p - x := rfl

/-- Reflections at `0`, `1` and `√2`. -/
def S : Set (Equiv.Perm ℝ) := {rf 0, rf 1, rf (Real.sqrt 2)}

abbrev G := Subgroup.closure S

lemma refl_isPlane (p : ℝ) : IsPlaneReflection ℝ (rf p) := by
  refine ⟨1, p, by simp, fun x => ?_⟩
  simp
  ring

lemma refl_aff (p : ℝ) : ∃ e t : ℝ, (e = 1 ∨ e = -1) ∧ ∀ x, rf p x = e * x + t :=
  ⟨-1, 2 * p, Or.inr rfl, fun x => by simp; ring⟩

/-- Every element of `G` is affine with linear part `±1`. -/
lemma affine (g : G) : ∃ e t : ℝ, (e = 1 ∨ e = -1) ∧ ∀ x, (g : Equiv.Perm ℝ) x = e * x + t := by
  obtain ⟨g, hg⟩ := g
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;> exact refl_aff _
  | one => exact ⟨1, 0, Or.inl rfl, fun x => by simp⟩
  | mul a b _ _ ha hb =>
    obtain ⟨e, t, he, h⟩ := ha
    obtain ⟨e', t', he', h'⟩ := hb
    refine ⟨e * e', e * t' + t, ?_, fun x => ?_⟩
    · rcases he with rfl | rfl <;> rcases he' with rfl | rfl <;> norm_num
    · simp only [Equiv.Perm.coe_mul, Function.comp_apply, h, h']
      ring
  | inv a _ ha =>
    obtain ⟨e, t, he, h⟩ := ha
    refine ⟨e, -e * t, he, fun x => ?_⟩
    have hx := h (a⁻¹ x)
    rw [show a (a⁻¹ x) = x from Equiv.apply_symm_apply a x] at hx
    have he2 : e * e = 1 := by rcases he with rfl | rfl <;> norm_num
    linear_combination (-e) * hx - (a⁻¹ x) * he2

lemma mem_S0 : rf 0 ∈ S := by simp [S]
lemma mem_S1 : rf 1 ∈ S := by simp [S]
lemma mem_S2 : rf (Real.sqrt 2) ∈ S := by simp [S]

end OMA.P_mo_383616

open OMA.P_mo_383616 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_383616.main) := by
  intro h
  have hS : ∀ r ∈ S, IsPlaneReflection ℝ r := by
    intro r hr
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl | rfl <;> exact refl_isPlane _
  obtain ⟨B, M, ⟨cs⟩⟩ := (h ℝ S hS).nonempty_system
  -- no simple reflection is trivial (parity homomorphism)
  have hpar : ∀ i, cs.simple i ≠ 1 := by
    intro i hi
    have hf : M.IsLiftable (fun _ : B => (-1 : ℤˣ)) := fun i j => by simp
    have h1 := cs.lift_apply_simple hf i
    rw [hi, map_one] at h1
    exact absurd h1 (by decide)
  -- each simple reflection is a point reflection
  have hrefl : ∀ i, ∃ t : ℝ, ∀ x, ((cs.simple i : G) : Equiv.Perm ℝ) x = -x + t := by
    intro i
    obtain ⟨e, t, he, hx⟩ := affine (cs.simple i)
    rcases he with rfl | rfl
    · exfalso
      apply hpar i
      have hss := cs.simple_mul_simple_self i
      have h2 := congrArg (fun g : G => (g : Equiv.Perm ℝ) 0) hss
      simp only [Subgroup.coe_mul, Equiv.Perm.mul_apply, hx, Subgroup.coe_one,
        Equiv.Perm.one_apply] at h2
      have ht : t = 0 := by linarith
      apply Subtype.ext
      apply Equiv.ext
      intro x
      rw [hx, ht]
      simp
    · exact ⟨t, fun x => by rw [hx]; ring⟩
  choose t ht using hrefl
  have hmul : ∀ i j x, ((cs.simple i * cs.simple j : G) : Equiv.Perm ℝ) x = x + (t i - t j) := by
    intro i j x
    simp only [Subgroup.coe_mul, Equiv.Perm.mul_apply, ht]
    ring
  have hM : ∀ i j, t i ≠ t j → M i j = 0 := by
    intro i j hne
    by_contra hM0
    have hpow : ∀ n : ℕ, ∀ x,
        (((cs.simple i * cs.simple j) ^ n : G) : Equiv.Perm ℝ) x = x + n * (t i - t j) := by
      intro n
      induction n with
      | zero => intro x; simp
      | succ n ih =>
        intro x
        rw [pow_succ', Subgroup.coe_mul, Equiv.Perm.mul_apply, hmul, ih]
        push_cast; ring
    have hp := cs.simple_mul_simple_pow i j
    have h0 := congrArg (fun g : G => (g : Equiv.Perm ℝ) 0) hp
    simp only [hpow, Subgroup.coe_one, Equiv.Perm.one_apply, zero_add] at h0
    have hd : t i - t j ≠ 0 := sub_ne_zero.2 hne
    have hn : ((M i j : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hM0
    exact mul_ne_zero hn hd h0
  by_cases h3 : ∃ i j k, t i ≠ t j ∧ t i ≠ t k ∧ t j ≠ t k
  · obtain ⟨i, j, k, hij, hik, hjk⟩ := h3
    classical
    let f : B → Equiv.Perm (Fin 4) := fun l =>
      if t l = t i then Equiv.swap 0 1 else if t l = t j then Equiv.swap 1 2 else Equiv.swap 2 3
    have hsq : ∀ l, f l * f l = 1 := by
      intro l
      simp only [f]
      split_ifs <;> exact Equiv.swap_mul_self _ _
    have hf : M.IsLiftable f := by
      intro l l'
      by_cases hll : t l = t l'
      · have : f l = f l' := by simp only [f, hll]
        rw [this, hsq, one_pow]
      · rw [hM l l' hll, pow_zero]
    have hcomm : (cs.simple i * cs.simple j) * (cs.simple i * cs.simple k) =
        (cs.simple i * cs.simple k) * (cs.simple i * cs.simple j) := by
      apply Subtype.ext
      apply Equiv.ext
      intro x
      simp only [Subgroup.coe_mul, Equiv.Perm.mul_apply, ht]
      ring
    have hc := congrArg (cs.lift ⟨f, hf⟩) hcomm
    simp only [map_mul, cs.lift_apply_simple hf] at hc
    have fi : f i = Equiv.swap 0 1 := by simp [f]
    have fj : f j = Equiv.swap 1 2 := by simp [f, Ne.symm hij]
    have fk : f k = Equiv.swap 2 3 := by simp [f, Ne.symm hik, Ne.symm hjk]
    rw [fi, fj, fk] at hc
    revert hc
    decide
  · push Not at h3
    -- all the `t l` lie in a two-element set `{a, b}`
    obtain ⟨a, b, hab⟩ : ∃ a b : ℝ, ∀ l, t l = a ∨ t l = b := by
      by_cases hB : Nonempty B
      · obtain ⟨i0⟩ := hB
        by_cases hj : ∃ j, t j ≠ t i0
        · obtain ⟨j, hj⟩ := hj
          refine ⟨t i0, t j, fun l => ?_⟩
          by_cases hl : t l = t i0
          · exact Or.inl hl
          · exact Or.inr (h3 i0 j l (Ne.symm hj) (Ne.symm hl)).symm
        · push Not at hj
          exact ⟨t i0, t i0, fun l => Or.inl (hj l)⟩
      · exact ⟨0, 0, fun l => absurd ⟨l⟩ hB⟩
    have hP : ∀ g : G, ∃ n : ℤ, (∀ x, (g : Equiv.Perm ℝ) x = x + n * (a - b)) ∨
        (∀ x, (g : Equiv.Perm ℝ) x = -x + a + n * (a - b)) := by
      intro g
      refine cs.simple_induction (p := fun g : G => ∃ n : ℤ,
        (∀ x, (g : Equiv.Perm ℝ) x = x + n * (a - b)) ∨
        (∀ x, (g : Equiv.Perm ℝ) x = -x + a + n * (a - b))) g ?_ ?_ ?_
      · intro l
        rcases hab l with hl | hl
        · exact ⟨0, Or.inr fun x => by rw [ht, hl]; ring⟩
        · exact ⟨-1, Or.inr fun x => by rw [ht, hl]; push_cast; ring⟩
      · exact ⟨0, Or.inl fun x => by simp⟩
      · rintro w w' ⟨n, hn⟩ ⟨n', hn'⟩
        simp only [Subgroup.coe_mul, Equiv.Perm.mul_apply]
        rcases hn with hn | hn <;> rcases hn' with hn' | hn'
        · exact ⟨n + n', Or.inl fun x => by rw [hn', hn]; push_cast; ring⟩
        · exact ⟨n + n', Or.inr fun x => by rw [hn', hn]; push_cast; ring⟩
        · exact ⟨n - n', Or.inr fun x => by rw [hn', hn]; push_cast; ring⟩
        · exact ⟨n - n', Or.inl fun x => by rw [hn', hn]; push_cast; ring⟩
    -- the translations by `-2` and `-2√2`
    have g1 : rf 0 * rf 1 ∈ G :=
      mul_mem (Subgroup.subset_closure mem_S0) (Subgroup.subset_closure mem_S1)
    have g2 : rf 0 * rf (Real.sqrt 2) ∈ G :=
      mul_mem (Subgroup.subset_closure mem_S0) (Subgroup.subset_closure mem_S2)
    obtain ⟨n, hn⟩ := hP ⟨_, g1⟩
    obtain ⟨n', hn'⟩ := hP ⟨_, g2⟩
    simp only [Equiv.Perm.mul_apply, refl_apply] at hn hn'
    have e1 : (n : ℝ) * (a - b) = -2 := by
      rcases hn with hn | hn
      · have := hn 0; linarith
      · have h0 := hn 0; have h1 := hn 1; linarith
    have e2 : (n' : ℝ) * (a - b) = -2 * Real.sqrt 2 := by
      rcases hn' with hn' | hn'
      · have := hn' 0; linarith
      · have h0 := hn' 0; have h1 := hn' 1; linarith
    have hn0 : (n : ℝ) ≠ 0 := by
      intro h0; rw [h0, zero_mul] at e1; norm_num at e1
    apply irrational_sqrt_two
    refine ⟨(n' : ℚ) / n, ?_⟩
    push_cast
    field_simp
    have : (n' : ℝ) * (a - b) * n = (n : ℝ) * (a - b) * n' := by ring
    rw [e1, e2] at this
    linarith
