import OMAStatements.S_mo_158546
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_158546.main := by
  intro Γ Q A B _ _ _ _ _ _ _ _ _ _ q hq a b ha ι hi hfixed hequiv V I hI
  refine ⟨?_, ?_, ?_⟩
  · intro d hd
    have hd1 : d 1 = 1 := by simpa using hd.2 1 1
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · exact (continuous_of_discreteTopology (f := ⇑ι)).comp (hd.1.comp hq.continuous)
    · intro x y
      have e1 : ι (d (q (x * y))) = ι (d (q x)) * a x (ι (d (q y))) := by
        rw [map_mul q, hd.2, map_mul ι, hequiv]
      exact e1
    · intro v
      refine ⟨1, fun n hn => ?_⟩
      simp [MonoidHom.mem_ker.mp (hI v hn), hd1]
  · intro d e hd he
    have hd1 : d 1 = 1 := by simpa using hd.2 1 1
    have he1 : e 1 = 1 := by simpa using he.2 1 1
    constructor
    · rintro ⟨t, ht⟩
      have hfix : ∀ n ∈ q.ker, a n t = t := by
        intro n hn
        have h1 := ht n
        rw [MonoidHom.mem_ker.mp hn, he1, hd1, map_one, mul_one] at h1
        calc a n t = t * (t⁻¹ * a n t) := (mul_inv_cancel_left t _).symm
          _ = t := by rw [← h1, mul_one]
      obtain ⟨u, rfl⟩ := (hfixed t).mpr hfix
      refine ⟨u, ?_⟩
      intro y
      obtain ⟨x, rfl⟩ := hq.surjective y
      apply hi
      rw [ht x, hequiv, map_mul ι, map_mul ι, map_inv ι]
    · rintro ⟨u, hu⟩
      refine ⟨ι u, ?_⟩
      intro x
      rw [hu (q x), hequiv, map_mul ι, map_mul ι, map_inv ι]
  · intro c hc
    constructor
    · rintro ⟨d, hd, t, ht⟩
      have hd1 : d 1 = 1 := by simpa using hd.2 1 1
      refine ⟨t, ?_⟩
      intro n hn
      have h1 := ht n
      rw [MonoidHom.mem_ker.mp hn, hd1, map_one] at h1
      calc c n = t * (t⁻¹ * c n * a n t) * (a n t)⁻¹ := by group
        _ = t * (a n t)⁻¹ := by rw [← h1, mul_one]
    · rintro ⟨t, ht⟩
      obtain ⟨c', hc'⟩ : ∃ c' : Γ → A, ∀ x, c' x = t⁻¹ * c x * a x t :=
        ⟨fun x => t⁻¹ * c x * a x t, fun x => rfl⟩
      have hcoc : ∀ x y, c' (x * y) = c' x * a x (c' y) := by
        intro x y
        simp only [hc', hc.2, map_mul, MulAut.mul_apply, map_inv]
        group
      have hker : ∀ n ∈ q.ker, c' n = 1 := by
        intro n hn
        rw [hc', ht n hn]
        group
      have hright : ∀ x, ∀ n ∈ q.ker, c' (x * n) = c' x := by
        intro x n hn
        rw [hcoc, hker n hn, map_one, mul_one]
      have hfix : ∀ x, ∀ n ∈ q.ker, a n (c' x) = c' x := by
        intro x n hn
        have h1 : c' (n * x) = a n (c' x) := by rw [hcoc, hker n hn, one_mul]
        have h2 : n * x = x * (x⁻¹ * n * x) := by group
        have h3 : x⁻¹ * n * x ∈ q.ker := by
          rw [MonoidHom.mem_ker] at hn ⊢
          simp [hn]
        calc a n (c' x) = c' (n * x) := h1.symm
          _ = c' (x * (x⁻¹ * n * x)) := by rw [← h2]
          _ = c' x := hright x _ h3
      have hfac : ∀ x x', q x = q x' → c' x = c' x' := by
        intro x x' h
        have h3 : x⁻¹ * x' ∈ q.ker := by
          rw [MonoidHom.mem_ker, map_mul, map_inv, h, inv_mul_cancel]
        calc c' x = c' (x * (x⁻¹ * x')) := (hright x _ h3).symm
          _ = c' x' := by rw [mul_inv_cancel_left]
      have hex : ∀ x, ∃ u : B, ι u = c' x := fun x => (hfixed (c' x)).mpr (hfix x)
      choose β hβ using hex
      have hs : ∀ y, ∃ x, q x = y := hq.surjective
      choose σ hσ using hs
      have hkey : ∀ x, ι (β (σ (q x))) = c' x := by
        intro x
        rw [hβ]
        exact hfac _ _ (hσ (q x))
      refine ⟨fun y => β (σ y), ⟨?_, ?_⟩, t, fun x => (hkey x).trans (hc' x)⟩
      · rw [hq.continuous_iff, continuous_discrete_rng]
        intro u
        have hcont : Continuous c' := by
          have hfun : c' = fun x => t⁻¹ * c x * a x t := funext hc'
          rw [hfun]
          exact (continuous_const.mul hc.1).mul (ha t)
        have hset : ((fun y => β (σ y)) ∘ q) ⁻¹' {u} = c' ⁻¹' {ι u} := by
          ext x
          simp only [Set.mem_preimage, Set.mem_singleton_iff, Function.comp_apply]
          rw [← hkey x]
          exact ⟨fun h => by rw [h], fun h => hi h⟩
        rw [hset]
        exact (isOpen_discrete _).preimage hcont
      · intro y y'
        obtain ⟨x, rfl⟩ := hq.surjective y
        obtain ⟨x', rfl⟩ := hq.surjective y'
        apply hi
        have e1 : ι (β (σ (q x * q x'))) = c' x * a x (c' x') := by
          rw [← map_mul q x x', hkey, hcoc]
        have e2 : ι (β (σ (q x)) * b (q x) (β (σ (q x')))) = c' x * a x (c' x') := by
          rw [map_mul ι, ← hequiv, hkey, hkey]
        exact e1.trans e2.symm
