import OMAStatements.S_mo_320884
import Mathlib

open Filter Set Topology

namespace OMA.P_mo_320884

private abbrev Bits := ℕ → Fin 2

private def flip (N : ℕ) (a : Bits) : Bits := fun i => if i < N then a i else 1 - a i

private def flipHomeo (N : ℕ) : Bits ≃ₜ Bits where
  toFun := flip N
  invFun := flip N
  left_inv a := by
    funext i
    by_cases hi : i < N <;> simp [flip, hi]
  right_inv a := by
    funext i
    by_cases hi : i < N <;> simp [flip, hi]
  continuous_toFun := by
    apply continuous_pi
    intro i
    exact (continuous_of_discreteTopology : Continuous (fun x : Fin 2 =>
      if i < N then x else 1 - x)).comp (continuous_apply i)
  continuous_invFun := by
    apply continuous_pi
    intro i
    exact (continuous_of_discreteTopology : Continuous (fun x : Fin 2 =>
      if i < N then x else 1 - x)).comp (continuous_apply i)

private def zeroSet (G : Ultrafilter ℕ) : Set Bits :=
  {a | ∀ᶠ i in (G : Filter ℕ), a i = 0}

private theorem flip_mem_iff (G : Ultrafilter ℕ) (hG : (G : Filter ℕ) ≤ atTop)
    (N : ℕ) (a : Bits) : flipHomeo N a ∈ zeroSet G ↔ a ∉ zeroSet G := by
  have ht : ∀ᶠ i in (G : Filter ℕ), N ≤ i := hG (eventually_ge_atTop N)
  have h : ∀ᶠ i in (G : Filter ℕ), flipHomeo N a i = 0 ↔ ¬ a i = 0 := by
    filter_upwards [ht] with i hi
    change (if i < N then a i else 1 - a i) = 0 ↔ ¬ a i = 0
    rw [if_neg (not_lt_of_ge hi)]
    generalize a i = b
    fin_cases b <;> decide
  change (∀ᶠ i in (G : Filter ℕ), flipHomeo N a i = 0) ↔
    ¬ ∀ᶠ i in (G : Filter ℕ), a i = 0
  exact (eventually_congr h).trans G.eventually_not

-- A tail flip preserves a sufficiently small cylinder and swaps the two ultrafilter limits.
private theorem not_borel_zeroSet (G : Ultrafilter ℕ) (hG : (G : Filter ℕ) ≤ atTop) :
    ¬ @MeasurableSet Bits (borel Bits) (zeroSet G) := by
  classical
  borelize Bits
  intro h
  obtain ⟨U, hUo, hEq⟩ := h.residualEq_isOpen
  have h_nonmeagre : ¬ IsMeagre (zeroSet G) := by
    intro hm
    have hc := hm.preimage_of_isOpenMap (flipHomeo 0).continuous (flipHomeo 0).isOpenMap
    have he : (flipHomeo 0) ⁻¹' zeroSet G = (zeroSet G)ᶜ := Set.ext (flip_mem_iff G hG 0)
    rw [he] at hc
    have hbad := hm.union hc
    rw [Set.union_compl_self] at hbad
    exact not_isMeagre_of_isOpen isOpen_univ Set.univ_nonempty hbad
  have hUne : U.Nonempty := by
    by_contra hn
    rw [Set.not_nonempty_iff_eq_empty.mp hn] at hEq
    apply h_nonmeagre
    rw [IsMeagre]
    filter_upwards [Filter.eventuallyEq_set.mp hEq] with a ha
    simpa using ha
  obtain ⟨a, ha⟩ := hUne
  obtain ⟨V, ⟨b, N, rfl⟩, haV, hVU⟩ :
      ∃ V ∈ {s : Set Bits | ∃ (b : Bits) (N : ℕ), s = PiNat.cylinder b N},
      a ∈ V ∧ V ⊆ U := (PiNat.isTopologicalBasis_cylinders (fun _ => Fin 2)).exists_subset_of_mem_open ha hUo
  have hflip : ∀ x ∈ PiNat.cylinder b N, flipHomeo N x ∈ PiNat.cylinder b N := by
    intro x hx
    apply PiNat.mem_cylinder_iff.mpr
    intro i hi
    change (if i < N then x i else 1 - x i) = b i
    simpa [hi] using PiNat.mem_cylinder_iff.mp hx i hi
  have hEq' := (Filter.eventuallyEq_set.mp hEq).filter_mono
    (tendsto_residual_of_isOpenMap (flipHomeo N).continuous (flipHomeo N).isOpenMap)
  have hgood : {x | (x ∈ zeroSet G ↔ x ∈ U) ∧
      (flipHomeo N x ∈ zeroSet G ↔ flipHomeo N x ∈ U)} ∈ residual Bits :=
    (Filter.eventuallyEq_set.mp hEq).and hEq'
  obtain ⟨x, hxV, hx⟩ := (dense_of_mem_residual hgood).inter_open_nonempty
    (PiNat.cylinder b N) (PiNat.isOpen_cylinder _ _ _) ⟨a, haV⟩
  exact (flip_mem_iff G hG N x).mp (hx.2.mpr (hVU (hflip x hxV))) (hx.1.mpr (hVU hxV))

-- The factorial boundaries make the discarded prefix negligible. Pairing blocks
-- lets the ultrafilter choose an offset for which that prefix is always small.
private def block (n : ℕ) : ℕ :=
  Nat.find (show ∃ j, n ≤ Nat.factorial (j + 1) from
    ⟨n, (Nat.le_succ n).trans (Nat.self_le_factorial _)⟩)

private theorem block_spec (n : ℕ) : n ≤ Nat.factorial (block n + 1) :=
  Nat.find_spec (p := fun j => n ≤ Nat.factorial (j + 1)) _

private theorem block_le {n j : ℕ} (h : n ≤ Nat.factorial (j + 1)) : block n ≤ j :=
  Nat.find_le h

private theorem block_tendsto : Tendsto block atTop atTop := by
  refine tendsto_atTop.mpr fun j => ?_
  filter_upwards [eventually_gt_atTop (Nat.factorial (j + 1))] with n hn
  by_contra! hj
  exact (hn.not_ge ((block_spec n).trans (Nat.factorial_le (by omega))))

private def pair (s n : ℕ) : ℕ := (block n + s) / 2

private theorem pair_tendsto (s : ℕ) : Tendsto (pair s) atTop atTop := by
  refine tendsto_atTop.mpr fun j => ?_
  filter_upwards [tendsto_atTop.mp block_tendsto (2 * j)] with n hn
  unfold pair
  omega

private theorem find_shift (F : Ultrafilter ℕ) :
    ∃ s, ∀ᶠ n in (F : Filter ℕ), (block n + s) % 2 = 1 := by
  rcases F.eventually_or.mp (Eventually.of_forall
    (fun n => show block n % 2 = 1 ∨ block n % 2 = 0 by omega)) with h | h
  · exact ⟨0, by simpa using h⟩
  · exact ⟨1, h.mono fun n hn => by omega⟩

private theorem pair_eq_on_tail {s n k : ℕ} (hpair : (block n + s) % 2 = 1)
    (hk : Nat.factorial (block n - 1) < k) (hkn : k ≤ n) : pair s k = pair s n := by
  have hupper := block_le (hkn.trans (block_spec n))
  have hlower : block n - 1 ≤ block k := by
    by_contra! h
    apply hk.not_ge
    exact (block_spec k).trans (Nat.factorial_le (by omega))
  unfold pair
  omega

private theorem block_factorial_lt {n : ℕ} (hn : 0 < block n) : Nat.factorial (block n) < n := by
  by_contra! h
  have h' : n ≤ Nat.factorial (block n - 1 + 1) := by rwa [show block n - 1 + 1 = block n by omega]
  have hh := block_le h'
  omega

private noncomputable def density (a : Bits) (n : ℕ) : ℝ :=
  (((Finset.Icc 1 n).filter (fun k => a k = 1)).card : ℝ) / (n : ℝ)

private theorem density_le {a : Bits} {n m : ℕ} (h : ∀ k, m < k → k ≤ n → a k = 0) :
    density a n ≤ (m : ℝ) / n := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  norm_cast
  calc
    _ ≤ (Finset.Icc 1 m).card := Finset.card_le_card (by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_Icc] at hk
      rw [Finset.mem_Icc]
      refine ⟨hk.1.1, le_of_not_gt fun hmk => ?_⟩
      have hh := h k hmk hk.1.2
      rw [hh] at hk
      exact zero_ne_one hk.2)
    _ = m := by simp [Nat.card_Icc]

private theorem density_tendsto (F : Ultrafilter ℕ) (hF : (F : Filter ℕ) ≤ atTop)
    (s : ℕ) (hs : ∀ᶠ n in (F : Filter ℕ), (block n + s) % 2 = 1)
    (a : Bits) (ha : ∀ᶠ n in (F : Filter ℕ), a (pair s n) = 0) :
    Tendsto (density (fun k => a (pair s k))) (F : Filter ℕ) (𝓝 0) := by
  have hblock := block_tendsto.mono_left hF
  have hbound : ∀ᶠ n in (F : Filter ℕ), density (fun k => a (pair s k)) n ≤ (1 : ℝ) / block n := by
    filter_upwards [hs, ha, tendsto_atTop.mp hblock 1] with n hn han hpos
    have hlt := block_factorial_lt (n := n) (by omega)
    have hf : Nat.factorial (block n) = block n * Nat.factorial (block n - 1) := by
      conv_lhs => rw [show block n = (block n - 1) + 1 by omega, Nat.factorial_succ]
      rw [show block n - 1 + 1 = block n by omega]
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hbpos : (0 : ℝ) < block n := by exact_mod_cast hpos
    refine (density_le (m := Nat.factorial (block n - 1)) (fun k hk hkn => ?_)).trans ?_
    · simpa only [pair_eq_on_tail hn hk hkn] using han
    · apply (div_le_div_iff₀ hnpos hbpos).2
      rw [one_mul, mul_comm]
      exact_mod_cast (show block n * Nat.factorial (block n - 1) ≤ n by omega)
  exact squeeze_zero' (Eventually.of_forall fun _ => by unfold density; positivity)
    hbound (tendsto_one_div_atTop_nhds_zero_nat.comp hblock)

private theorem density_flip_add (a : Bits) {n : ℕ} (hn : 0 < n) :
    density a n + density (flip 0 a) n = 1 := by
  classical
  have hp : ∀ k, flip 0 a k = 1 ↔ ¬ a k = 1 := by
    intro k
    simp only [flip, Nat.not_lt_zero, if_false]
    generalize a k = b
    fin_cases b <;> decide
  unfold density
  rw [Finset.filter_congr (fun k _ => hp k), ← add_div, ← Nat.cast_add]
  rw [Finset.card_filter_add_card_filter_not, Nat.card_Icc]
  simp [show (n : ℝ) ≠ 0 by exact_mod_cast hn.ne']

theorem density_not_borel :
    ∀ F : Ultrafilter ℕ, (F : Filter ℕ) ≤ Filter.atTop →
    ¬ @MeasurableSet (ℕ → Fin 2) (borel (ℕ → Fin 2))
      {a : ℕ → Fin 2 | Tendsto (density a) (F : Filter ℕ) (𝓝 0)} := by
  intro F hF
  borelize Bits
  intro h
  obtain ⟨s, hs⟩ := find_shift F
  let G := F.map (pair s)
  have hG : (G : Filter ℕ) ≤ atTop := by
    rw [Ultrafilter.coe_map]
    exact (pair_tendsto s).mono_left hF
  let encode : Bits → Bits := fun a k => a (pair s k)
  have hc : Continuous encode := continuous_pi fun k => continuous_apply (pair s k)
  apply not_borel_zeroSet G hG
  have heq : encode ⁻¹' {a | Tendsto (density a) (F : Filter ℕ) (𝓝 0)} = zeroSet G := by
    ext a
    change Tendsto (density (encode a)) (F : Filter ℕ) (𝓝 0) ↔ a ∈ zeroSet G
    have hz : ∀ b : Bits, b ∈ zeroSet G → Tendsto (density (encode b)) (F : Filter ℕ) (𝓝 0) := by
      intro b hb
      apply density_tendsto F hF s hs b
      change (∀ᶠ i in (G : Filter ℕ), b i = 0) at hb
      rwa [Ultrafilter.coe_map] at hb
    refine ⟨fun ha => ?_, hz a⟩
    by_contra hna
    have hflip := hz _ ((flip_mem_iff G hG 0 a).2 hna)
    change Tendsto (density (flip 0 (encode a))) (F : Filter ℕ) (𝓝 0) at hflip
    have hzero : Tendsto (fun n => density (encode a) n + density (flip 0 (encode a)) n)
        (F : Filter ℕ) (𝓝 0) := by simpa using ha.add hflip
    have hone : Tendsto (fun n => density (encode a) n + density (flip 0 (encode a)) n)
        (F : Filter ℕ) (𝓝 1) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [hF (eventually_gt_atTop 0)] with n hn
      exact (density_flip_add _ hn).symm
    exact zero_ne_one (tendsto_nhds_unique hzero hone)
  rw [← heq]
  exact hc.measurable h

end OMA.P_mo_320884

open OMA.P_mo_320884 in
theorem OMA.solution : type_of% @OMA.S_mo_320884.main := density_not_borel
