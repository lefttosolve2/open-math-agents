import OMAStatements.S_mo_445946

open Function Set

namespace OMA.S_mo_445946

private theorem lift_iterate_ball {X : Type*} [MetricSpace X] {f : X → X}
    {lam δ : ℝ} (hlam : 0 < lam)
    (hexpand : ∀ x y : X, dist x y ≤ δ → lam * dist x y ≤ dist (f x) (f y))
    (hball : ∀ x : X, Metric.ball (f x) δ ⊆ f '' Metric.ball x δ)
    (n : ℕ) (x y : X) (hy : y ∈ Metric.ball ((f^[n]) x) δ) :
    ∃ z : X, (f^[n]) z = y ∧ lam ^ n * dist z x ≤ dist y ((f^[n]) x) := by
  induction n generalizing y with
  | zero => exact ⟨y, rfl, by simp⟩
  | succ n ih =>
      rw [iterate_succ_apply'] at hy
      obtain ⟨v, hv, hvy⟩ := hball ((f^[n]) x) hy
      obtain ⟨z, hz, hdist⟩ := ih v hv
      refine ⟨z, by rw [iterate_succ_apply', hz, hvy], ?_⟩
      calc
        lam ^ (n + 1) * dist z x = lam * (lam ^ n * dist z x) := by rw [pow_succ]; ring
        _ ≤ lam * dist v ((f^[n]) x) := mul_le_mul_of_nonneg_left hdist hlam.le
        _ ≤ dist y ((f^[n + 1]) x) := by
          rw [iterate_succ_apply', ← hvy]
          exact hexpand v ((f^[n]) x) (Metric.mem_ball.mp hv).le

private theorem exact_of_mixing {X : Type*} [MetricSpace X] [CompactSpace X] {f : X → X}
    {lam δ : ℝ} (hlam : 1 < lam) (hδ : 0 < δ)
    (hexpand : ∀ x y : X, dist x y ≤ δ → lam * dist x y ≤ dist (f x) (f y))
    (hball : ∀ x : X, Metric.ball (f x) δ ⊆ f '' Metric.ball x δ)
    (hmix : TopologicallyMixing f) : TopologicallyExact f := by
  classical
  intro U hU hUne
  obtain ⟨x, hx⟩ := hUne
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.mp hU x hx
  have hrhalf : 0 < r / 2 := half_pos hr
  have hδhalf : 0 < δ / 2 := half_pos hδ
  have hlampos : 0 < lam := zero_lt_one.trans hlam
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (δ / (r / 2)) hlam
  -- A finite cover lets one mixing time work for every target point.
  have hcover : (univ : Set X) ⊆ ⋃ c : X, Metric.ball c (δ / 2) :=
    fun y _ => mem_iUnion.mpr ⟨y, Metric.mem_ball_self hδhalf⟩
  obtain ⟨centers, hcenters⟩ := isCompact_univ.elim_finite_subcover
    (fun c : X => Metric.ball c (δ / 2)) (fun _ => Metric.isOpen_ball) hcover
  choose threshold hthreshold using fun c : X =>
    hmix (Metric.ball x (r / 2)) (Metric.ball c (δ / 2))
      Metric.isOpen_ball ⟨x, Metric.mem_ball_self hrhalf⟩
      Metric.isOpen_ball ⟨c, Metric.mem_ball_self hδhalf⟩
  let n := max N (centers.sup threshold)
  have hsize : δ < lam ^ n * (r / 2) :=
    (div_lt_iff₀ hrhalf).mp (hN.trans_le (pow_le_pow_right₀ hlam.le (le_max_left _ _)))
  refine ⟨n, eq_univ_of_forall fun y => ?_⟩
  obtain ⟨c, hcy⟩ := mem_iUnion.mp (hcenters (mem_univ y))
  obtain ⟨hc, hyc⟩ := mem_iUnion.mp hcy
  have hcn : threshold c ≤ n := (Finset.le_sup hc).trans (le_max_right _ _)
  obtain ⟨w, ⟨z, hz, hzw⟩, hwc⟩ := hthreshold c n hcn
  have hyw : dist y ((f^[n]) z) < δ := by
    rw [hzw]
    have hyc' := Metric.mem_ball.mp hyc
    have hwc' := Metric.mem_ball.mp hwc
    exact (dist_triangle_right y w c).trans_lt (by linarith)
  obtain ⟨u, huy, hudist⟩ :=
    lift_iterate_ball hlampos hexpand hball n z y (Metric.mem_ball.mpr hyw)
  have huz : dist u z < r / 2 :=
    (mul_lt_mul_iff_of_pos_left (pow_pos hlampos n)).mp (hudist.trans_lt (hyw.trans hsize))
  have hux : dist u x < r :=
    (dist_triangle u z x).trans_lt (by linarith [Metric.mem_ball.mp hz])
  exact ⟨u, hrU (Metric.mem_ball.mpr hux), huy⟩

private theorem mixing_of_exact {X : Type*} [MetricSpace X] {f : X → X}
    (hexact : TopologicallyExact f) : TopologicallyMixing f := by
  classical
  have hsurj : Surjective f := by
    intro y
    by_contra hy
    -- A point outside the range cannot be reached from the complement of its singleton.
    have hyc : f y ∈ ({y} : Set X)ᶜ := by
      intro hfy
      exact hy ⟨y, mem_singleton_iff.mp hfy⟩
    obtain ⟨n, hn⟩ := hexact ({y} : Set X)ᶜ isClosed_singleton.isOpen_compl ⟨f y, hyc⟩
    have hymem : y ∈ (f^[n]) '' ({y} : Set X)ᶜ := hn.symm ▸ mem_univ y
    obtain ⟨z, hz, hzy⟩ := hymem
    cases n with
    | zero => exact hz (mem_singleton_iff.mpr hzy)
    | succ n => exact hy ⟨(f^[n]) z, by simpa only [iterate_succ_apply'] using hzy⟩
  intro U V hU hUne _ hVne
  obtain ⟨n₀, hn₀⟩ := hexact U hU hUne
  refine ⟨n₀, fun n hn => ?_⟩
  have himage : (f^[n]) '' U = univ := calc
    (f^[n]) '' U = (f^[n - n₀]) '' ((f^[n₀]) '' U) := by
      rw [image_image]
      change (f^[n]) '' U = ((f^[n - n₀]) ∘ (f^[n₀])) '' U
      rw [← iterate_add, Nat.sub_add_cancel hn]
    _ = univ := by rw [hn₀, image_univ, (hsurj.iterate _).range_eq]
  rwa [himage, univ_inter]

end OMA.S_mo_445946

theorem OMA.solution : type_of% @OMA.S_mo_445946.main := by
  intro X _ _ f _ ⟨lam, δ, hlam, hδ, hexpand, hneighborhood⟩
  have hball (x : X) : Metric.ball (f x) δ ⊆ f '' Metric.ball x δ :=
    subset_closure.trans ((hneighborhood x).trans interior_subset)
  exact ⟨OMA.S_mo_445946.exact_of_mixing hlam hδ hexpand hball, OMA.S_mo_445946.mixing_of_exact⟩
