import OMAStatements.S_arxiv_2502_04051

open OMA.S_arxiv_2502_04051

variable {V : Type} [AddCommGroup V] [Module ℚ V]

private theorem pow_apply_succ (f : Module.End ℚ V) (n : ℕ) (x : V) :
    (f ^ (n + 1)) x = f ((f ^ n) x) := by
  rw [pow_succ']
  rfl

private theorem restrict_power {W : Submodule ℚ V} {f : Module.End ℚ V}
    {g : Module.End ℚ W} (hg : ∀ x : W, (g x : V) = f x) (n : ℕ) (x : W) :
    ((g ^ n) x : V) = (f ^ n) x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_apply_succ, pow_apply_succ, hg, ih]

private theorem exp_eq_finite (f : Module.End ℚ V) (x : V) {n : ℕ}
    (hx : (f ^ n) x = 0) :
    localExp f x = ∑ j ∈ Finset.range n, (↑j.factorial : ℚ)⁻¹ • (f ^ j) x := by
  unfold localExp
  apply finsum_eq_sum_of_support_subset
  intro i hi
  rw [Finset.mem_coe, Finset.mem_range]
  by_contra! hni
  have hz : (f ^ i) x = 0 := by
    rw [show i = i - n + n by omega, pow_add]
    change (f ^ (i - n)) ((f ^ n) x) = 0
    rw [hx, map_zero]
  exact hi (by simp [hz])

private theorem restrict_exponential {W : Submodule ℚ V} {f : Module.End ℚ V}
    {g : Module.End ℚ W} (hg : ∀ x : W, (g x : V) = f x)
    (hn : IsNilpotent g) (x : W) :
    (IsNilpotent.exp g x : V) = localExp f x := by
  obtain ⟨n, hn⟩ := hn
  have hfx : (f ^ n) x = 0 := by
    rw [← restrict_power hg, hn]
    rfl
  rw [exp_eq_finite f x hfx, IsNilpotent.exp_eq_sum hn]
  simp [LinearMap.sum_apply, restrict_power hg]

private theorem localExp_add {f g : Module.End ℚ V}
    (hfg : Commute f g) (hf : LocallyNilpotent f) (hg : LocallyNilpotent g) :
    LocallyNilpotent (f + g) ∧ ∀ x, localExp (f + g) x = localExp f (localExp g x) := by
  have hpoint (x : V) : (∃ k, ((f + g) ^ k) x = 0) ∧
      localExp (f + g) x = localExp f (localExp g x) := by
    obtain ⟨m, hm⟩ := hf x
    obtain ⟨n, hn⟩ := hg x
    let W := (f ^ m).ker ⊓ (g ^ n).ker
    have hfW : ∀ y ∈ W, f y ∈ W := by
      intro y hy
      change (f ^ m) y = 0 ∧ (g ^ n) y = 0 at hy
      change (f ^ m) (f y) = 0 ∧ (g ^ n) (f y) = 0
      have e₁ : (f ^ m) (f y) = f ((f ^ m) y) :=
        LinearMap.congr_fun ((Commute.refl f).pow_left m).eq y
      have e₂ : (g ^ n) (f y) = f ((g ^ n) y) :=
        LinearMap.congr_fun (hfg.symm.pow_left n).eq y
      simp [e₁, e₂, hy.1, hy.2]
    have hgW : ∀ y ∈ W, g y ∈ W := by
      intro y hy
      change (f ^ m) y = 0 ∧ (g ^ n) y = 0 at hy
      change (f ^ m) (g y) = 0 ∧ (g ^ n) (g y) = 0
      have e₁ : (f ^ m) (g y) = g ((f ^ m) y) :=
        LinearMap.congr_fun (hfg.pow_left m).eq y
      have e₂ : (g ^ n) (g y) = g ((g ^ n) y) :=
        LinearMap.congr_fun ((Commute.refl g).pow_left n).eq y
      simp [e₁, e₂, hy.1, hy.2]
    let fW : Module.End ℚ W := f.restrict hfW
    let gW : Module.End ℚ W := g.restrict hgW
    let xW : W := ⟨x, hm, hn⟩
    have ef : ∀ y : W, (fW y : V) = f y := fun _ => rfl
    have eg : ∀ y : W, (gW y : V) = g y := fun _ => rfl
    have eadd : ∀ y : W, ((fW + gW) y : V) = (f + g) y := fun _ => rfl
    have hfN : IsNilpotent fW := by
      refine ⟨m, LinearMap.ext fun y => Subtype.ext ?_⟩
      rw [restrict_power ef]
      exact y.2.1
    have hgN : IsNilpotent gW := by
      refine ⟨n, LinearMap.ext fun y => Subtype.ext ?_⟩
      rw [restrict_power eg]
      exact y.2.2
    have commuteW : Commute fW gW :=
      LinearMap.ext fun y => Subtype.ext (LinearMap.congr_fun hfg.eq y)
    have haddN := commuteW.isNilpotent_add hfN hgN
    constructor
    · obtain ⟨k, hk⟩ := haddN
      refine ⟨k, ?_⟩
      change ((f + g) ^ k) (xW : V) = 0
      rw [← restrict_power eadd, hk]
      rfl
    · calc
        localExp (f + g) x = ↑(IsNilpotent.exp (fW + gW) xW) :=
          (restrict_exponential eadd haddN xW).symm
        _ = ↑(IsNilpotent.exp fW (IsNilpotent.exp gW xW)) := by
          rw [IsNilpotent.exp_add_of_commute commuteW hfN hgN]
          rfl
        _ = localExp f (localExp g x) := by
          rw [restrict_exponential ef hfN, restrict_exponential eg hgN]
  exact ⟨fun x => (hpoint x).1, fun x => (hpoint x).2⟩

theorem OMA.solution : type_of% @OMA.S_arxiv_2502_04051.main := by
  intro V _ _ maps
  induction maps with
  | nil =>
    intro _ _
    refine ⟨fun x => ⟨1, by simp⟩, fun x => ?_⟩
    change localExp (0 : Module.End ℚ V) x = x
    rw [exp_eq_finite _ _ (n := 1) (by simp)]
    simp
  | cons f fs ih =>
    intro h nilpotent
    obtain ⟨commutes, pairwise⟩ := List.pairwise_cons.mp h
    obtain ⟨hs, heq⟩ := ih pairwise (fun g hg => nilpotent g (List.mem_cons_of_mem _ hg))
    have hsum := localExp_add (Commute.list_sum_right f fs commutes)
      (nilpotent f List.mem_cons_self) hs
    refine ⟨hsum.1, fun x => ?_⟩
    simp only [List.sum_cons, List.foldr_cons, hsum.2, heq]
