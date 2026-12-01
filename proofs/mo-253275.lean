import OMAStatements.S_mo_253275

namespace RankOneAux

open OMA.S_mo_253275
open LinearMap

section RankOne

variable {M N : Type} [AddCommGroup M] [AddCommGroup N]
  [Module.IsTorsionFree ℤ M] [Module.IsTorsionFree ℤ N]

lemma primitive_relation (hM : Module.rank ℤ M = 1) (x y : M) :
    ∃ u v : ℤ, IsCoprime u v ∧ u • x + v • y = 0 := by
  have hdep : ¬ LinearIndependent ℤ ![x, y] := by
    intro h
    have hcard := h.cardinal_le_rank
    rw [hM, Cardinal.mk_fin] at hcard
    norm_num at hcard
  rw [LinearIndependent.pair_iff] at hdep
  push Not at hdep
  obtain ⟨u, v, h, hne⟩ := hdep
  have hg : 0 < u.gcd v := by
    by_contra! h'
    have hz : u.gcd v = 0 := Nat.eq_zero_of_le_zero h'
    exact hne (Int.gcd_eq_zero_iff.mp hz).1 (Int.gcd_eq_zero_iff.mp hz).2
  obtain ⟨u', v', hg', hu, hv⟩ := Int.exists_gcd_one hg
  refine ⟨u', v', Int.isCoprime_iff_gcd_eq_one.mpr hg', ?_⟩
  have hmul : (u.gcd v : ℤ) • (u' • x + v' • y) = 0 := by
    calc
      _ = (u' * u.gcd v) • x + (v' * u.gcd v) • y := by module
      _ = u • x + v • y := by rw [← hu, ← hv]
      _ = 0 := h
  exact (smul_eq_zero.mp hmul).resolve_left (by exact_mod_cast hg.ne')

lemma zero_of_map_zero (hM : Module.rank ℤ M = 1) (f : M →ₗ[ℤ] N)
    {x : M} (hx : x ≠ 0) (hf : f x = 0) : f = 0 := by
  ext y
  obtain ⟨u, v, hc, h⟩ := primitive_relation hM y x
  have hu : u ≠ 0 := by
    intro hu
    have hv : v = 0 := (smul_eq_zero.mp (by simpa [hu] using h : v • x = 0)).resolve_right hx
    rcases hc with ⟨a, b, h⟩
    simp [hu, hv] at h
  have hm := congrArg f h
  simp only [map_add, map_smul, hf, smul_zero, add_zero, map_zero] at hm
  change f y = 0
  exact (smul_eq_zero.mp hm).resolve_left hu

lemma injective_rank_one (hM : Module.rank ℤ M = 1) (f : M →ₗ[ℤ] N)
    (hf : f ≠ 0) : Function.Injective f := by
  apply LinearMap.ker_eq_bot.mp
  refine le_antisymm (fun x hx => (Submodule.mem_bot ℤ).mpr ?_) bot_le
  by_contra h
  exact hf (zero_of_map_zero hM f h (LinearMap.mem_ker.mp hx))

lemma common_generator (hM : Module.rank ℤ M = 1) (x y : M) :
    ∃ z : M, ∃ u v : ℤ, x = u • z ∧ y = v • z := by
  obtain ⟨a, b, ⟨c, d, hcd⟩, h⟩ := primitive_relation hM x y
  let z := d • x - c • y
  have hx : (c * a + d * b) • x = x := by rw [hcd, one_smul]
  have hy : (c * a + d * b) • y = y := by rw [hcd, one_smul]
  refine ⟨z, b, -a, ?_, ?_⟩
  · dsimp [z]
    linear_combination (norm := module) -hx + c • h
  · dsimp [z]
    linear_combination (norm := module) -hy + d • h

lemma mod_prime_span (hM : Module.rank ℤ M = 1) {p : ℕ} (hp : p.Prime)
    {a : M} (ha : ¬ ∃ z : M, (p : ℤ) • z = a) (b : M) :
    ∃ k : ℤ, ∃ z : M, b = k • a + (p : ℤ) • z := by
  obtain ⟨w, u, v, hu, hv⟩ := common_generator hM a b
  have hpu : ¬ (p : ℤ) ∣ u := by
    rintro ⟨k, rfl⟩
    exact ha ⟨k • w, by rw [hu, mul_smul]⟩
  obtain ⟨c, d, hcd⟩ := ((Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr hpu).symm
  refine ⟨v * c, (v * d) • w, ?_⟩
  have h : (c * u + d * (p : ℤ)) • (v • w) = v • w := by rw [hcd, one_smul]
  rw [hu, hv]
  linear_combination (norm := module) -h

lemma bounded_submodule (hM : Module.rank ℤ M = 1) (n : ℕ)
    (hn : 0 < n) (S : Submodule ℤ M) (h : ∀ x : M, (n : ℤ) • x ∈ S) :
    ∃ d : ℕ, 0 < d ∧ ∀ x : M, x ∈ S ↔ ∃ y : M, (d : ℤ) • y = x := by
  induction n using Nat.strong_induction_on generalizing S with
  | h n ih =>
    by_cases h1 : n = 1
    · subst n
      refine ⟨1, by decide, fun x => ?_⟩
      have hx := h x
      simp at hx
      simp [hx]
    obtain ⟨p, hp, k, rfl⟩ := Nat.exists_prime_and_dvd h1
    have hk : 0 < k := Nat.pos_of_ne_zero (by intro hk; simp [hk] at hn)
    have hlt : k < p * k := by nlinarith [hp.one_lt]
    by_cases hS : ∀ a ∈ S, ∃ y : M, (p : ℤ) • y = a
    · let f : M →ₗ[ℤ] M := (p : ℤ) • LinearMap.id
      have hf (x : M) : f x = (p : ℤ) • x := rfl
      have hm (x : M) : (k : ℤ) • x ∈ S.comap f := by
        rw [Submodule.mem_comap, hf, ← mul_smul, ← Nat.cast_mul]
        exact h x
      obtain ⟨d, hd, hD⟩ := ih k hlt hk (S.comap f) hm
      refine ⟨p * d, Nat.mul_pos hp.pos hd, fun x => ?_⟩
      constructor
      · intro hx
        obtain ⟨y, rfl⟩ := hS x hx
        have hy : y ∈ S.comap f := hx
        obtain ⟨z, rfl⟩ := (hD y).mp hy
        exact ⟨z, by rw [Nat.cast_mul, mul_smul]⟩
      · rintro ⟨y, rfl⟩
        rw [Nat.cast_mul, mul_smul]
        exact (hD ((d : ℤ) • y)).mpr ⟨y, rfl⟩
    · push Not at hS
      obtain ⟨a, ha, hnot⟩ := hS
      apply ih k hlt hk S
      intro b
      obtain ⟨c, y, hy⟩ := mod_prime_span hM hp (fun ⟨z, hz⟩ => hnot z hz) b
      rw [hy, smul_add, ← mul_smul (k : ℤ) (p : ℤ), mul_comm (k : ℤ) (p : ℤ), ← Nat.cast_mul]
      exact S.add_mem (S.smul_mem _ (S.smul_mem _ ha)) (h y)

lemma mutually_embedded_rank_one (hM : Module.rank ℤ M = 1) (hN : Module.rank ℤ N = 1)
    (f : M →ₗ[ℤ] N) (g : N →ₗ[ℤ] M) (hf : f ≠ 0) (hg : g ≠ 0) :
    Nonempty (M ≃ₗ[ℤ] N) := by
  have hfi := injective_rank_one hM f hf
  have hgi := injective_rank_one hN g hg
  obtain ⟨x, hx⟩ := (rank_pos_iff_exists_ne_zero (R := ℤ)).mp (by rw [hN]; simp)
  obtain ⟨a, b, hc, hab⟩ := primitive_relation hN (f (g x)) x
  have hb : b ≠ 0 := by
    intro hb
    have hfg : f (g x) ≠ 0 := by
      exact (hfi.ne (hgi.ne hx)).trans_eq (by simp)
    have ha : a = 0 := (smul_eq_zero.mp (by simpa [hb] using hab : a • f (g x) = 0)).resolve_right hfg
    rcases hc with ⟨u, v, h⟩
    simp [ha, hb] at h
  let hmap : N →ₗ[ℤ] N := a • (f.comp g) + b • LinearMap.id
  have hzero : hmap = 0 := zero_of_map_zero hN hmap hx hab
  have hmem (y : N) : b • y ∈ LinearMap.range f := by
    refine ⟨(-a) • g y, ?_⟩
    have he := LinearMap.congr_fun hzero y
    change a • f (g y) + b • y = 0 at he
    rw [map_smul]
    linear_combination (norm := module) -he
  have hm (y : N) : (b.natAbs : ℤ) • y ∈ LinearMap.range f := by
    rcases Int.natAbs_eq b with h | h
    · have hy := hmem y
      rw [h] at hy
      exact hy
    · have hy := hmem y
      rw [h, neg_smul] at hy
      simpa only [neg_neg] using (LinearMap.range f).neg_mem hy
  obtain ⟨d, hd, hrange⟩ := bounded_submodule hN b.natAbs (Int.natAbs_pos.mpr hb) _ hm
  let df : N →ₗ[ℤ] N := (d : ℤ) • LinearMap.id
  have eqRange : LinearMap.range df = LinearMap.range f := by
    ext y
    exact (hrange y).symm
  have hdi : Function.Injective df := by
    exact smul_right_injective N (show (d : ℤ) ≠ 0 by exact_mod_cast hd.ne')
  exact ⟨(LinearEquiv.ofInjective f hfi).trans
    ((LinearEquiv.ofEq _ _ eqRange.symm).trans (LinearEquiv.ofInjective df hdi).symm)⟩

end RankOne

section Splittings

variable {U M A C : Type} [AddCommGroup U] [AddCommGroup M] [AddCommGroup A] [AddCommGroup C]

lemma no_small_split (hC : Indecomposable C) (hU : 0 < Module.rank ℤ U)
    (hlt : Module.rank ℤ U < Module.rank ℤ C) (i : U →ₗ[ℤ] C) (r : C →ₗ[ℤ] U)
    (hi : Function.LeftInverse r i) : False := by
  let S := LinearMap.range i
  let p : C →ₗ[ℤ] S := i.rangeRestrict.comp r
  have hp (x : S) : p x = x := by
    apply Subtype.ext
    obtain ⟨y, hy⟩ := x.property
    change i (r x.val) = x.val
    rw [← hy, hi]
  have hcompl := LinearMap.isCompl_of_proj hp
  rcases hC S _ hcompl with h | h
  · have hr := (LinearEquiv.ofInjective i hi.injective).rank_eq
    change Module.rank ℤ U = Module.rank ℤ S at hr
    rw [h, rank_bot] at hr
    exact hU.ne' hr
  · have he : S = ⊤ := by simpa [h] using hcompl.sup_eq_top
    have hsurj := LinearMap.range_eq_top.mp he
    exact hlt.ne (LinearEquiv.ofBijective i ⟨hi.injective, hsurj⟩).rank_eq

lemma no_small_split_via_right (e : M ≃ₗ[ℤ] (A × C)) (hC : Indecomposable C)
    (hU : 0 < Module.rank ℤ U) (hlt : Module.rank ℤ U < Module.rank ℤ C)
    (i : U →ₗ[ℤ] M) (r : M →ₗ[ℤ] U) (hi : Function.LeftInverse r i) :
    ¬ ((∀ a : A, r (e.symm (a, 0)) = 0) ∨ (∀ u : U, (e (i u)).1 = 0)) := by
  intro h
  let j : U →ₗ[ℤ] C := (LinearMap.snd ℤ A C).comp (e.toLinearMap.comp i)
  let s : C →ₗ[ℤ] U := r.comp (e.symm.toLinearMap.comp (LinearMap.inr ℤ A C))
  apply no_small_split hC hU hlt j s
  intro u
  change r (e.symm (0, (e (i u)).2)) = u
  have hsum : r (e.symm ((e (i u)).1, 0)) + r (e.symm (0, (e (i u)).2)) = u := by
    rw [← map_add, ← map_add]
    simpa using hi u
  rcases h with h₁ | h₂
  · simpa only [h₁, zero_add] using hsum
  · simpa only [h₂, Prod.mk_zero_zero, map_zero, zero_add] using hsum

end Splittings

section MainProof

variable {X Y B A C : Type}
  [AddCommGroup X] [AddCommGroup Y] [AddCommGroup B] [AddCommGroup A] [AddCommGroup C]
  [Module.IsTorsionFree ℤ X] [Module.IsTorsionFree ℤ Y] [Module.IsTorsionFree ℤ A]

lemma equal_left_factors_impossible (e : ((A × A) × B) ≃ₗ[ℤ] (A × C))
    (hA : Module.rank ℤ A = 1) (hC : Module.rank ℤ C = 3) (hCi : Indecomposable C) : False := by
  let p := e.symm.toLinearMap.comp (LinearMap.inl ℤ A C)
  let q₁ := (LinearMap.fst ℤ A A).comp (LinearMap.fst ℤ (A × A) B)
  let q₂ := (LinearMap.snd ℤ A A).comp (LinearMap.fst ℤ (A × A) B)
  obtain ⟨a, ha⟩ := (rank_pos_iff_exists_ne_zero (R := ℤ)).mp (by rw [hA]; simp)
  obtain ⟨u, v, ⟨m, n, hmn⟩, h⟩ := primitive_relation hA (q₁ (p a)) (q₂ (p a))
  let r := u • q₁ + v • q₂
  have hr : r.comp p = 0 := zero_of_map_zero hA _ ha h
  let i : A →ₗ[ℤ] (A × A) × B :=
    (LinearMap.inl ℤ (A × A) B).comp
      ((m • (LinearMap.id : A →ₗ[ℤ] A)).prod (n • (LinearMap.id : A →ₗ[ℤ] A)))
  have hi : Function.LeftInverse r i := by
    intro x
    change u • (m • x) + v • (n • x) = x
    rw [← mul_smul, ← mul_smul, ← add_smul, mul_comm u m, mul_comm v n, hmn, one_smul]
  apply no_small_split_via_right e hCi (by simp [hA]) (by rw [hA, hC]; norm_num) i r hi
  exact Or.inl (fun a => LinearMap.congr_fun hr a)

lemma different_ranks_impossible (e : ((X × Y) × B) ≃ₗ[ℤ] (A × C))
    (hX : Module.rank ℤ X = 1) (hY : Module.rank ℤ Y = 1) (hA : Module.rank ℤ A = 1)
    (hC : Module.rank ℤ C = 3) (hCi : Indecomposable C) : False := by
  let p := e.symm.toLinearMap.comp (LinearMap.inl ℤ A C)
  let q := (LinearMap.fst ℤ A C).comp e.toLinearMap
  let i₁ := (LinearMap.inl ℤ (X × Y) B).comp (LinearMap.inl ℤ X Y)
  let i₂ := (LinearMap.inl ℤ (X × Y) B).comp (LinearMap.inr ℤ X Y)
  let r₁ := (LinearMap.fst ℤ X Y).comp (LinearMap.fst ℤ (X × Y) B)
  let r₂ := (LinearMap.snd ℤ X Y).comp (LinearMap.fst ℤ (X × Y) B)
  have h₁ := no_small_split_via_right e hCi (by simp [hX])
    (by rw [hX, hC]; norm_num) i₁ r₁ (fun _ => rfl)
  have h₂ := no_small_split_via_right e hCi (by simp [hY])
    (by rw [hY, hC]; norm_num) i₂ r₂ (fun _ => rfl)
  obtain ⟨e₁⟩ := mutually_embedded_rank_one hA hX (r₁.comp p) (q.comp i₁)
    (fun h => h₁ (Or.inl (fun a => LinearMap.congr_fun h a)))
    (fun h => h₁ (Or.inr (fun x => LinearMap.congr_fun h x)))
  obtain ⟨e₂⟩ := mutually_embedded_rank_one hA hY (r₂.comp p) (q.comp i₂)
    (fun h => h₂ (Or.inl (fun a => LinearMap.congr_fun h a)))
    (fun h => h₂ (Or.inr (fun y => LinearMap.congr_fun h y)))
  exact equal_left_factors_impossible (((e₁.prodCongr e₂).prodCongr
    (LinearEquiv.refl ℤ B)).trans e) hA hC hCi

end MainProof

end RankOneAux

theorem OMA.solution : type_of% @OMA.S_mo_253275.main := by
  intro B₁ B₂ B₃ C₁ C₂ _ _ _ _ _ _ _ _ _ _
  intro h₁ h₂ _ h₄ h₅ _ _ _ _ hC
  rintro ⟨e⟩
  exact RankOneAux.different_ranks_impossible e h₁ h₂ h₄ h₅ hC
