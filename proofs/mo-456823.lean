import OMAStatements.S_mo_456823

/-!
Proof of `OMA.S_mo_456823.main`:
Suppose `webbModule k ≅ directSumIntervals k J hJ` over a field `k`.
1. At `t = 0`, `webbSubmodule k 0 = ⊤` (all sequences `ℕ → k`). Each summand `i` with `0 ∈ J i`
   gives a nonzero vector `v i ∈ webbSubmodule k 0`. Since `⋂_{m : ℕ} range (map (-m → 0)) = {0}`,
   every `i` with `0 ∈ J i` must omit `-m` from `J i` for some `m : ℕ`.
2. For each `m : ℕ`, the set `S m = {i | 0 ∈ J i ∧ -m ∉ J i}` maps via restriction to `Fin m → k`
   to a linearly independent family, hence `S m` is finite; thus `I₀ = {i | 0 ∈ J i}` is countable.
3. Because `{v i | i ∈ I₀}` spans `ℕ → k`, every vector in an explicit uncountable linearly
   independent family `{c b | b : ℕ → Bool}` lies in the span of a finite subset of `I₀`.
   Since `Finset I₀` is countable while `ℕ → Bool` is uncountable, some finite subset `F₀ ⊆ I₀`
   captures `F₀.card + 1` members of the family, contradicting `finrank` bounds.
-/

namespace OMA.Proof_mo_456823

open CategoryTheory OMA.S_mo_456823

private noncomputable def prefixCode (b : ℕ → Bool) (m : ℕ) : ℕ :=
  Encodable.encode (List.ofFn (fun j : Fin m => b j))

private theorem prefixCode_injective :
    ∀ {b₁ b₂ : ℕ → Bool} {m₁ m₂ : ℕ},
      prefixCode b₁ m₁ = prefixCode b₂ m₂ →
        m₁ = m₂ ∧ ∀ j : ℕ, j < m₁ → b₁ j = b₂ j := by
  intro b₁ b₂ m₁ m₂ h
  have hlist : List.ofFn (fun j : Fin m₁ => b₁ j) = List.ofFn (fun j : Fin m₂ => b₂ j) :=
    Encodable.encode_injective h
  have hlen : m₁ = m₂ := by
    have := congr_arg List.length hlist
    simpa using this
  subst hlen
  refine ⟨rfl, ?_⟩
  intro j hj
  have hget := congr_arg (fun l : List Bool => l[j]?) hlist
  simpa [hj] using hget

private noncomputable def uncountableBasis (k : Type) [Field k] (b : ℕ → Bool) (n : ℕ) : k := by
  classical
  exact if ∃ m : ℕ, prefixCode b m = n then 1 else 0

private theorem linearIndependent_uncountableBasis (k : Type) [Field k] :
    LinearIndependent k (uncountableBasis k) := by
  classical
  rw [linearIndependent_iff']
  intro s g hg b₀ hb₀
  have hchoose : ∀ b : ℕ → Bool, ∃ m : ℕ, b ≠ b₀ → b m ≠ b₀ m := by
    intro b
    by_cases h : b = b₀
    · exact ⟨0, fun hne => False.elim (hne h)⟩
    · obtain ⟨m, hm⟩ := Function.ne_iff.mp h
      exact ⟨m, fun _ => hm⟩
  choose mDiff hmDiff using hchoose
  let M : ℕ := s.sup mDiff + 1
  let n₀ : ℕ := prefixCode b₀ M
  have heval := congr_fun hg n₀
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at heval
  have hsum : ∑ b ∈ s, g b * uncountableBasis k b n₀ = g b₀ := by
    rw [Finset.sum_eq_single b₀]
    · simp [uncountableBasis, n₀]
    · intro b hbs hne
      have h0 : uncountableBasis k b n₀ = 0 := by
        simp only [uncountableBasis]
        rw [if_neg]
        rintro ⟨m, hm⟩
        obtain ⟨rfl, hagree⟩ := prefixCode_injective hm
        have hm_lt : mDiff b < M :=
          Nat.lt_succ_of_le (Finset.le_sup (f := mDiff) hbs)
        exact hmDiff b hne (hagree (mDiff b) hm_lt)
      rw [h0, mul_zero]
    · intro hnot
      exact False.elim (hnot hb₀)
  rwa [hsum] at heval

private theorem webbSubmodule_zero_all {k : Type} [Field k] (f : ℕ → k) :
    f ∈ webbSubmodule k 0 := by
  intro n hn
  have h0 : (-min ⌊(0 : ℝ)⌋ 0 : ℤ) = 0 := by norm_num
  rw [h0] at hn
  omega

private theorem webbSubmodule_neg_nat {k : Type} [Field k] (m : ℕ) (f : ℕ → k) :
    f ∈ webbSubmodule k (-(m : ℝ)) ↔ ∀ n : ℕ, n < m → f n = 0 := by
  have hm : ⌊-(m : ℝ)⌋ = -(m : ℤ) := by
    rw [← Int.cast_natCast, ← Int.cast_neg, Int.floor_intCast]
  have hmin : -min ⌊-(m : ℝ)⌋ 0 = (m : ℤ) := by
    rw [hm, min_eq_left (by omega)]
    omega
  constructor
  · intro hf n hn
    exact hf n (by rw [hmin]; exact Int.ofNat_lt.mpr hn)
  · intro hf n hn
    rw [hmin] at hn
    exact hf n (Int.ofNat_lt.mp hn)

private theorem no_interval_decomp (k : Type) [Field k]
    (ι : Type) (J : ι → Set ℝ) (hJ : ∀ i, Set.OrdConnected (J i))
    (e : webbModule k ≅ directSumIntervals k J hJ) : False := by
  classical
  let hom0 : webbSubmodule k 0 →ₗ[k] DirectSum ι (fun i => intervalFiber k (J i) 0) :=
    (e.app 0).hom.hom
  let inv0 : DirectSum ι (fun i => intervalFiber k (J i) 0) →ₗ[k] webbSubmodule k 0 :=
    (e.app 0).inv.hom
  have hinv_hom : ∀ x, inv0 (hom0 x) = x := fun x =>
    congrArg (fun f : (webbModule k).obj 0 ⟶ (webbModule k).obj 0 => f.hom x)
      (e.hom_inv_id_app 0)
  have hhom_inv : ∀ y, hom0 (inv0 y) = y := fun y =>
    congrArg (fun f : (directSumIntervals k J hJ).obj 0 ⟶ (directSumIntervals k J hJ).obj 0 =>
      f.hom y) (e.inv_hom_id_app 0)
  let I₀ : Set ι := {i : ι | (0 : ℝ) ∈ J i}
  let u : ∀ i : I₀, DirectSum ι (fun j => intervalFiber k (J j) 0) := fun i =>
    DirectSum.of (fun j => intervalFiber k (J j) 0) i.1
      ⟨1, by
        have hi0 : (0 : ℝ) ∈ J i.1 := i.2
        dsimp only [intervalFiber]; rw [if_pos hi0]; trivial⟩
  let v : I₀ → webbSubmodule k 0 := fun i => inv0 (u i)
  have hv_ne : ∀ i : I₀, v i ≠ 0 := by
    intro i h0
    have hu0 : u i = 0 := by
      rw [← hhom_inv (u i)]
      change hom0 (v i) = 0
      rw [h0, map_zero]
    have hcoord :=
      congr_arg (fun z : DirectSum ι (fun j => intervalFiber k (J j) 0) => (z i.1).1) hu0
    simp [u, DirectSum.of_eq_same] at hcoord
  have homit : ∀ i : I₀, ∃ m : ℕ, (-(m : ℝ)) ∉ J i.1 := by
    intro i
    by_contra hall
    push Not at hall
    have hv_zero : ∀ n : ℕ, (v i).1 n = 0 := by
      intro n
      let m : ℕ := n + 1
      have hm0 : (-(m : ℝ)) ≤ 0 := by linarith
      let φ : (-(m : ℝ) : ℝ) ⟶ (0 : ℝ) := homOfLE hm0
      have hmem : (-(m : ℝ)) ∈ J i.1 := hall m
      let um : DirectSum ι (fun j => intervalFiber k (J j) (-(m : ℝ))) :=
        DirectSum.of (fun j => intervalFiber k (J j) (-(m : ℝ))) i.1
          ⟨1, by dsimp only [intervalFiber]; rw [if_pos hmem]; trivial⟩
      have hmap_u : ((directSumIntervals k J hJ).map φ).hom um = u i := by
        refine DFinsupp.ext fun j => Subtype.ext ?_
        by_cases hj : j = i.1
        · subst hj
          change (DirectSum.lmap (fun l => intervalMap k (J l) (-(m : ℝ)) 0) um i.1).1 =
            (u i i.1).1
          rw [DirectSum.lmap_apply]
          dsimp only [u, um, intervalMap]
          have hi0 : (0 : ℝ) ∈ J i.1 := i.2
          rw [DirectSum.of_eq_same, DirectSum.of_eq_same, dif_pos hi0, dif_pos hmem]
          rfl
        · change (DirectSum.lmap (fun l => intervalMap k (J l) (-(m : ℝ)) 0) um j).1 =
            (u i j).1
          rw [DirectSum.lmap_apply]
          dsimp only [u, um]
          rw [DirectSum.of_eq_of_ne _ _ _ hj,
            DirectSum.of_eq_of_ne _ _ _ hj]
          change (intervalMap k (J j) (-(m : ℝ)) 0 0).1 = (0 : k)
          rw [map_zero]
          rfl
      have hnat_val : inv0 (((directSumIntervals k J hJ).map φ).hom um) =
          ((webbModule k).map φ).hom ((e.inv.app (-(m : ℝ))).hom um) :=
        congrArg (fun f => f.hom um) (e.inv.naturality φ)
      have hv_eq : v i = ((webbModule k).map φ).hom ((e.app (-(m : ℝ))).inv.hom um) := by
        change inv0 (u i) = _
        rw [← hmap_u]
        exact hnat_val
      have hv_in : (v i).1 ∈ webbSubmodule k (-(m : ℝ)) := by
        rw [hv_eq]
        exact ((e.app (-(m : ℝ))).inv.hom um).2
      exact (webbSubmodule_neg_nat m (v i).1).mp hv_in n (Nat.lt_succ_self n)
    exact hv_ne i (Subtype.ext (funext hv_zero))
  let S : ℕ → Set I₀ := fun m => {i : I₀ | (-(m : ℝ)) ∉ J i.1}
  have hS_finite : ∀ m : ℕ, (S m).Finite := by
    intro m
    let π : webbSubmodule k 0 →ₗ[k] (Fin m → k) :=
      { toFun := fun f j => f.1 j.1
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hli : LinearIndependent k (fun i : S m => π (v i.1)) := by
      rw [linearIndependent_iff']
      intro T c hc i₀ hi₀
      let w : webbSubmodule k 0 := ∑ i ∈ T, c i • v i.1
      have hw0 : π w = 0 := by
        simpa [w, map_sum, map_smul] using hc
      have hw_mem : w.1 ∈ webbSubmodule k (-(m : ℝ)) := by
        rw [webbSubmodule_neg_nat]
        intro n hn
        exact congr_fun hw0 ⟨n, hn⟩
      have hm0 : (-(m : ℝ)) ≤ 0 := by linarith
      let φ : (-(m : ℝ) : ℝ) ⟶ (0 : ℝ) := homOfLE hm0
      have hw_eq : w = ((webbModule k).map φ).hom ⟨w.1, hw_mem⟩ := rfl
      have hnat_val : hom0 (((webbModule k).map φ).hom ⟨w.1, hw_mem⟩) =
          ((directSumIntervals k J hJ).map φ).hom ((e.app (-(m : ℝ))).hom.hom ⟨w.1, hw_mem⟩) :=
        congrArg (fun f => f.hom ⟨w.1, hw_mem⟩) (e.hom.naturality φ)
      let rhsVec : DirectSum ι (fun j => intervalFiber k (J j) 0) :=
        ((directSumIntervals k J hJ).map φ).hom ((e.app (-(m : ℝ))).hom.hom ⟨w.1, hw_mem⟩)
      have hhom_w : hom0 w = rhsVec := (congrArg hom0 hw_eq).trans hnat_val
      have hcoord := congr_arg (fun z : DirectSum ι (fun j => intervalFiber k (J j) 0) =>
        (z i₀.1.1).1) hhom_w
      have hsum_hom : hom0 w = ∑ i ∈ T, c i • u i.1 := by
        simp only [w, map_sum, map_smul, v, hhom_inv]
      have hlhs : (hom0 w i₀.1.1).1 = c i₀ := by
        rw [hsum_hom]
        simp only [DirectSum.sum_apply, DirectSum.smul_apply, AddSubmonoidClass.coe_finsetSum,
          SetLike.val_smul, smul_eq_mul]
        rw [Finset.sum_eq_single i₀]
        · dsimp only [u]
          rw [DirectSum.of_eq_same]
          simp
        · intro i _ hne
          have hne' : i₀.1.1 ≠ i.1.1 := fun h => hne (Subtype.ext (Subtype.ext h.symm))
          dsimp only [u]
          rw [DirectSum.of_eq_of_ne _ _ _ hne']
          simp
        · intro hnot
          exact False.elim (hnot hi₀)
      have hrhs : (rhsVec i₀.1.1).1 = 0 := by
        let xM : DirectSum ι (fun j => intervalFiber k (J j) (-(m : ℝ))) :=
          (e.app (-(m : ℝ))).hom.hom ⟨w.1, hw_mem⟩
        change (DirectSum.lmap (fun l => intervalMap k (J l) (-(m : ℝ)) 0) xM i₀.1.1).1 = 0
        rw [DirectSum.lmap_apply]
        have hout : (-(m : ℝ)) ∉ J i₀.1.1 := i₀.2
        dsimp only [intervalMap]
        by_cases h0 : (0 : ℝ) ∈ J i₀.1.1
        · rw [dif_pos h0, dif_neg hout]; rfl
        · rw [dif_neg h0]; rfl
      rw [hlhs, hrhs] at hcoord
      exact hcoord
    have hfin : Finite (S m) := hli.finite
    exact Set.finite_coe_iff.mp hfin
  have hI0_countable : Countable I₀ := by
    have hcov : (Set.univ : Set I₀) = ⋃ m : ℕ, S m := by
      ext i
      simp only [Set.mem_univ, Set.mem_iUnion, S, Set.mem_ofPred_eq, true_iff]
      exact homit i
    rw [← Set.countable_univ_iff, hcov]
    exact Set.countable_iUnion (fun m => (hS_finite m).countable)
  have hspan : ∀ x : webbSubmodule k 0, x ∈ Submodule.span k (Set.range v) := by
    intro x
    have hx_mem : hom0 x ∈ Submodule.span k (Set.range u) := by
      let y := hom0 x
      have hy : y = ∑ j ∈ y.support, DirectSum.of (fun i => intervalFiber k (J i) 0) j (y j) :=
        (DirectSum.sum_support_of y).symm
      rw [show hom0 x = y from rfl, hy]
      refine Submodule.sum_mem _ fun j hj => ?_
      have hj0 : y j ≠ 0 := DFinsupp.mem_support_iff.mp hj
      have hj_in : j ∈ I₀ := by
        by_contra hnot
        apply hj0
        apply Subtype.ext
        have hj' : (0 : ℝ) ∉ J j := hnot
        have hfib : intervalFiber k (J j) 0 = ⊥ := if_neg hj'
        have hmem' : (y j).1 ∈ (⊥ : Submodule k k) := hfib ▸ (y j).2
        exact hmem'
      have heq : DirectSum.of (fun i => intervalFiber k (J i) 0) j (y j) =
          (y j).1 • u ⟨j, hj_in⟩ := by
        refine DFinsupp.ext fun i => Subtype.ext ?_
        by_cases hi : i = j
        · subst hi
          dsimp only [u]
          rw [DirectSum.smul_apply, DirectSum.of_eq_same, DirectSum.of_eq_same]
          simp
        · dsimp only [u]
          rw [DirectSum.smul_apply, DirectSum.of_eq_of_ne _ _ _ hi,
            DirectSum.of_eq_of_ne _ _ _ hi]
          simp
      rw [heq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j, hj_in⟩, rfl⟩)
    have himg : inv0 (hom0 x) ∈ Submodule.span k (Set.range v) := by
      have hmap := Submodule.apply_mem_span_image_of_mem_span (f := inv0) hx_mem
      rwa [← Set.range_comp] at hmap
    rwa [hinv_hom] at himg
  have hex_fin : ∀ b : ℕ → Bool, ∃ F : Finset I₀,
      (⟨uncountableBasis k b, webbSubmodule_zero_all _⟩ : webbSubmodule k 0) ∈
        Submodule.span k (v '' (F : Set I₀)) := by
    intro b
    have hb := hspan ⟨uncountableBasis k b, webbSubmodule_zero_all _⟩
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hb
    obtain ⟨c, hc⟩ := hb
    refine ⟨c.support, ?_⟩
    rw [← hc, Finsupp.sum]
    refine Submodule.sum_mem _ fun i hi => ?_
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
  choose F hF using hex_fin
  have hUnc : ¬ Countable (ℕ → Bool) := by
    intro hcnt
    obtain ⟨g, hg⟩ := exists_surjective_nat (ℕ → Bool)
    obtain ⟨n, hn⟩ := hg (fun m => !(g m m))
    have hcontr := congr_fun hn n
    cases hval : g n n <;> simp [hval] at hcontr
  have hExInf : ∃ F₀ : Finset I₀, ({b : ℕ → Bool | F b = F₀}).Infinite := by
    by_contra hfin
    push Not at hfin
    apply hUnc
    have hcov : (Set.univ : Set (ℕ → Bool)) = ⋃ F₀ : Finset I₀, {b : ℕ → Bool | F b = F₀} := by
      ext b; simp
    rw [← Set.countable_univ_iff, hcov]
    exact Set.countable_iUnion (fun F₀ => (hfin F₀).countable)
  obtain ⟨F₀, hInf⟩ := hExInf
  obtain ⟨T, hTF, hTcard⟩ := hInf.exists_subset_card_eq (F₀.card + 1)
  let W : Submodule k (webbSubmodule k 0) := Submodule.span k (v '' (F₀ : Set I₀))
  let vecs : T → W := fun b =>
    ⟨⟨uncountableBasis k b.1, webbSubmodule_zero_all _⟩, by
      have hbmem : b.1 ∈ {b : ℕ → Bool | F b = F₀} := hTF b.2
      rw [Set.mem_ofPred_eq] at hbmem
      dsimp only [W]
      rw [← hbmem]
      exact hF b.1⟩
  have hli_vecs : LinearIndependent k vecs := by
    let proj : W →ₗ[k] (ℕ → k) :=
      { toFun := fun w => w.1.1
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hcomp : proj ∘ vecs = uncountableBasis k ∘ Subtype.val := rfl
    have hli_comp : LinearIndependent k (proj ∘ vecs) := by
      rw [hcomp]
      exact (linearIndependent_uncountableBasis k).comp Subtype.val Subtype.coe_injective
    exact LinearIndependent.of_comp proj hli_comp
  have : Module.Finite k W :=
    Module.Finite.span_of_finite k ((F₀.finite_toSet).image v)
  have hcard_le : Fintype.card T ≤ Module.finrank k W :=
    hli_vecs.fintype_card_le_finrank
  have hrank_le : Module.finrank k W ≤ F₀.card := by
    have hW_eq : W = Submodule.span k (↑(F₀.image v) : Set (webbSubmodule k 0)) := by
      dsimp [W]; rw [Finset.coe_image]
    have h1 := finrank_span_le_card (R := k) (↑(F₀.image v) : Set (webbSubmodule k 0))
    have hle : (↑(F₀.image v) : Set (webbSubmodule k 0)).toFinset ⊆ F₀.image v := by
      intro x hx
      simpa using hx
    rw [← hW_eq] at h1
    exact (h1.trans (Finset.card_le_card hle)).trans Finset.card_image_le
  have hTcard' : Fintype.card T = F₀.card + 1 := by
    simpa using hTcard
  omega

theorem main :
    ∀ (k : Type) [Field k],
      ¬ ∃ (ι : Type) (J : ι → Set ℝ) (hJ : ∀ i, Set.OrdConnected (J i)),
        Nonempty (webbModule k ≅ directSumIntervals k J hJ) := by
  intro k _ ⟨ι, J, hJ, ⟨e⟩⟩
  exact no_interval_decomp k ι J hJ e

end OMA.Proof_mo_456823

theorem OMA.solution : type_of% @OMA.S_mo_456823.main := OMA.Proof_mo_456823.main
