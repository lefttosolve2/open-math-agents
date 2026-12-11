import OMAStatements.S_mo_331288

-- Credit: @para1lel

namespace OMA.R_mo_331288_R1

open Set Filter TopologicalSpace OMA.S_mo_331288

private abbrev Free := {u : Ultrafilter ℕ // (u : Filter ℕ) ≤ cofinite}

private def basic (s : Set ℕ) : Set Free := {u | s ∈ (u.val : Filter ℕ)}

private theorem closedFree : IsClosed {u : Ultrafilter ℕ | (u : Filter ℕ) ≤ cofinite} := by
  have h : {u : Ultrafilter ℕ | (u : Filter ℕ) ≤ cofinite} =
      ⋂ n : ℕ, {u : Ultrafilter ℕ | ({n}ᶜ : Set ℕ) ∈ u} := by
    ext u
    simp [Filter.le_cofinite_iff_compl_singleton_mem]
  rw [h]
  exact isClosed_iInter fun n => ultrafilter_isClosed_basic ({n}ᶜ : Set ℕ)

private theorem compactFree : CompactSpace Free :=
  isCompact_iff_compactSpace.mp closedFree.isCompact

private theorem openBasic (s : Set ℕ) : IsOpen (basic s) :=
  (ultrafilter_isOpen_basic s).preimage continuous_subtype_val

private theorem memInfinite (u : Free) {s : Set ℕ} (hs : u ∈ basic s) : s.Infinite := by
  intro hf
  have hc : sᶜ ∈ (u.val : Filter ℕ) := u.property hf.compl_mem_cofinite
  exact (Ultrafilter.compl_mem_iff_notMem.mp hc) hs

private theorem basicNonempty {s : Set ℕ} (hs : s.Infinite) : (basic s).Nonempty := by
  letI : NeBot (cofinite ⊓ 𝓟 s) := hs.cofinite_inf_principal_neBot
  let u := Ultrafilter.of (cofinite ⊓ 𝓟 s)
  have hu := Ultrafilter.of_le (cofinite ⊓ 𝓟 s)
  exact ⟨⟨u, hu.trans inf_le_left⟩, le_principal_iff.mp (hu.trans inf_le_right)⟩

private theorem basicSubset {s t : Set ℕ} (h : (s \ t).Finite) : basic s ⊆ basic t := by
  intro u hu
  have hc : (s \ t)ᶜ ∈ (u.val : Filter ℕ) := u.property h.compl_mem_cofinite
  refine mem_of_superset (inter_mem hu hc) ?_
  intro n hn
  by_contra hnt
  exact hn.2 ⟨hn.1, hnt⟩

private theorem pseudoIntersection (u : Free) (s : ℕ → Set ℕ) (hs : ∀ n, u ∈ basic (s n)) :
    ∃ t : Set ℕ, t.Infinite ∧ ∀ n, (t \ s n).Finite := by
  classical
  let B (n : ℕ) := ⋂ i ∈ Iic n, s i
  have hB (n : ℕ) : (B n).Infinite := memInfinite u <|
    (Filter.biInter_mem (finite_le_nat n)).mpr fun i _ => hs i
  have hChoice (n k : ℕ) : ∃ a ∈ B n, k < a := by
    obtain ⟨a, ha, hak⟩ := (hB n).exists_notMem_finite (finite_le_nat k)
    exact ⟨a, ha, lt_of_not_ge hak⟩
  let pick (n k : ℕ) := (hChoice n k).choose
  have pickMem (n k : ℕ) : pick n k ∈ B n := (hChoice n k).choose_spec.1
  have pickGt (n k : ℕ) : k < pick n k := (hChoice n k).choose_spec.2
  let a : ℕ → ℕ := Nat.rec (pick 0 0) fun n k => pick (n + 1) k
  have ha (n : ℕ) : a n ∈ B n := by
    cases n with
    | zero => exact pickMem 0 0
    | succ n => exact pickMem (n + 1) (a n)
  have haInj : Function.Injective a := (strictMono_nat_of_lt_succ fun n => pickGt (n + 1) (a n)).injective
  refine ⟨range a, Set.infinite_range_of_injective haInj, fun n => ((finite_lt_nat n).image a).subset ?_⟩
  rintro _ ⟨⟨k, rfl⟩, hn⟩
  have hk : k < n := lt_of_not_ge fun hnk => hn (mem_iInter₂.mp (ha k) n hnk)
  exact ⟨k, hk, rfl⟩

private theorem freeAlmostP : IsAlmostPSpace Free := by
  classical
  intro G hG hNe
  obtain ⟨u, hu⟩ := hNe
  obtain ⟨U, hU, rfl⟩ := hG.eq_iInter_nat
  have hBase := isTopologicalBasis_subtype (α := Ultrafilter ℕ) ultrafilterBasis_is_basis
    (fun u => (u : Filter ℕ) ≤ cofinite)
  have hRefine (n : ℕ) : ∃ s : Set ℕ, u ∈ basic s ∧ basic s ⊆ U n := by
    obtain ⟨_, ⟨_, ⟨s, rfl⟩, rfl⟩, hus, hsub⟩ :=
      hBase.exists_subset_of_mem_open (mem_iInter.mp hu n) (hU n)
    exact ⟨s, hus, hsub⟩
  choose s hs hsub using hRefine
  obtain ⟨t, ht, hdiff⟩ := pseudoIntersection u s hs
  have htU : basic t ⊆ ⋂ n, U n :=
    subset_iInter fun n => (basicSubset (hdiff n)).trans (hsub n)
  exact (basicNonempty ht).mono (interior_maximal htU (openBasic t))

private def Irreducible {Y : Type} [TopologicalSpace Y] (p : Free → Y) : Prop :=
  ∀ C : Set Free, IsClosed C → p '' C = univ → C = univ

private theorem imageAlmostP {Y : Type} [TopologicalSpace Y] [T2Space Y]
    {p : Free → Y} (hp : Continuous p) (hs : Function.Surjective p)
    (hirr : Irreducible p) : IsAlmostPSpace Y := by
  letI := compactFree
  intro G hG hNe
  have hPre : (p ⁻¹' G).Nonempty := by
    obtain ⟨y, hy⟩ := hNe
    obtain ⟨x, rfl⟩ := hs y
    exact ⟨x, hy⟩
  let U := interior (p ⁻¹' G)
  have hU : U.Nonempty := freeAlmostP _ (hG.preimage hp) hPre
  let V := (p '' Uᶜ)ᶜ
  have hVopen : IsOpen V := (hp.isClosedMap _ isOpen_interior.isClosed_compl).isOpen_compl
  have hVne : V.Nonempty := by
    by_contra hn
    have he : p '' Uᶜ = univ := eq_univ_of_forall fun y => by
      by_contra hy
      exact hn ⟨y, hy⟩
    have hc := hirr Uᶜ isOpen_interior.isClosed_compl he
    obtain ⟨x, hx⟩ := hU
    exact (show x ∈ Uᶜ from hc.symm ▸ mem_univ x) hx
  have hVG : V ⊆ G := by
    intro y hy
    obtain ⟨x, rfl⟩ := hs y
    apply interior_subset (s := p ⁻¹' G)
    by_contra hx
    exact hy ⟨x, hx, rfl⟩
  exact hVne.mono (interior_maximal hVG hVopen)

private def LiftOrbit {Y : Type} [TopologicalSpace Y] (p : Free → Y) (a : Y) : Set Y :=
  {b | ∃ (g : Free ≃ₜ Free) (h : Y ≃ₜ Y), (∀ x, p (g x) = h (p x)) ∧ h a = b}

private theorem homogeneityOfOrbit {Y : Type} [TopologicalSpace Y] {p : Free → Y} {a : Y}
    (h : LiftOrbit p a = univ) : IsHomogeneous Y := by
  intro x y
  obtain ⟨_, hx, _, ex⟩ := show x ∈ LiftOrbit p a from h.symm ▸ mem_univ x
  obtain ⟨_, hy, _, ey⟩ := show y ∈ LiftOrbit p a from h.symm ▸ mem_univ y
  exact ⟨hx.symm.trans hy, by rw [Homeomorph.trans_apply, ← ex, hx.symm_apply_apply, ey]⟩

/-- A connected nontrivial Hausdorff quotient of the free-ultrafilter space has
an irreducible quotient map and a dense orbit under homeomorphisms admitting lifts. -/
def H1 : Prop :=
  ∃ (Y : Type) (_ : TopologicalSpace Y), T2Space Y ∧ ConnectedSpace Y ∧ Nontrivial Y ∧
    ∃ p : Free → Y, Continuous p ∧ Function.Surjective p ∧ Irreducible p ∧
      ∃ a : Y, Dense (LiftOrbit p a)

/-- The fiber saturation of a dense orbit under liftable homeomorphisms is
compact for connected irreducible Hausdorff quotients of the free-ultrafilter space. -/
def H2 : Prop :=
  ∀ (Y : Type) [TopologicalSpace Y] [T2Space Y] [ConnectedSpace Y]
    (p : Free → Y), Continuous p → Function.Surjective p → Irreducible p →
      ∀ a : Y, Dense (LiftOrbit p a) → IsCompact (p ⁻¹' LiftOrbit p a)

theorem main : H1 → H2 → type_of% @OMA.S_mo_331288.main := by
  intro h₁ h₂
  obtain ⟨Y, t, ht, hc, hn, p, hp, hs, hirr, a, hd⟩ := h₁
  letI := t
  letI := ht
  letI := hc
  letI := hn
  letI := compactFree
  have hK : CompactSpace Y := hs.compactSpace hp
  have hInf : Infinite Y := by
    rw [← not_finite_iff_infinite]
    intro hF
    letI := hF
    obtain ⟨x, y, hxy⟩ := exists_pair_ne Y
    have hCl : IsClopen ({x} : Set Y) := ⟨isClosed_singleton, isOpen_discrete _⟩
    rcases isClopen_iff.mp hCl with h | h
    · exact (notMem_empty x) (h ▸ mem_singleton x)
    · exact hxy (mem_singleton_iff.mp (h.symm ▸ mem_univ y)).symm
  have hImage : p '' (p ⁻¹' LiftOrbit p a) = LiftOrbit p a := hs.image_preimage _
  have hClosed : IsClosed (LiftOrbit p a) :=
    hImage ▸ ((h₂ Y p hp hs hirr a hd).image hp).isClosed
  exact ⟨Y, t, hInf, hK, ht, homogeneityOfOrbit (hClosed.closure_eq ▸ hd.closure_eq),
    imageAlmostP hp hs hirr⟩

end OMA.R_mo_331288_R1
