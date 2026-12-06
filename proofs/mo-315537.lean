import OMAStatements.S_mo_315537

namespace OMAProof315537

open scoped DirectSum TensorProduct
open Module OMA.S_mo_315537 OMA.S_mo_315537.Letter

private theorem total_all_none {X : Type} [DecidableEq X] (s : List (Option X))
    (hs : ∀ x ∈ s, x = none) : total s = 0 := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    have ha := hs a (by simp)
    have ht := ih (fun x hx => hs x (by simp [hx]))
    simp only [total, List.map_cons, List.sum_cons]
    change emit a + total s = 0
    rw [ha, ht]
    rfl

private theorem internal_mem {u v : Word} (hv : v ∈ internal u) :
    v.length = u.length ∧ z ∈ v := by
  induction u generalizing v with
  | nil => simp [internal] at hv
  | cons a u ih =>
    simp only [internal, List.mem_append, List.mem_map] at hv
    rcases hv with ⟨b, hb, rfl⟩ | ⟨w, hw, rfl⟩
    · cases a <;> simp [diff, optList] at hb
      subst b
      simp
    · rcases ih hw with ⟨hl, hz⟩
      simp [hl, hz]

private theorem adjacent_mem {u v : Word} (hv : v ∈ adjacent u) :
    v.length + 1 = u.length ∧ z ∈ v := by
  induction u using adjacent.induct generalizing v with
  | case1 => simp [adjacent] at hv
  | case2 => simp [adjacent] at hv
  | case3 a b u ih =>
    simp only [adjacent, List.mem_append, List.mem_map] at hv
    rcases hv with ⟨c, hc, rfl⟩ | ⟨w, hw, rfl⟩
    · cases a <;> cases b <;> simp [mult, optList] at hc
      subst c
      simp
    · rcases ih hw with ⟨hl, hz⟩
      simp only [List.length_cons] at hl ⊢
      exact ⟨by omega, by simp [hz]⟩

private theorem barD_mem {u v : Word} (hv : v ∈ barD u) :
    u.length ≤ v.length + 1 ∧ z ∈ v := by
  simp only [barD, List.mem_append] at hv
  rcases hv with hv | hv
  · obtain ⟨h, hz⟩ := internal_mem hv
    exact ⟨by omega, hz⟩
  · obtain ⟨h, hz⟩ := adjacent_mem hv
    exact ⟨by omega, hz⟩

private theorem e_with_z (u v : Word) (hz : z ∈ u ∨ z ∈ v)
    (hl : 1 < u.length + v.length) : e u v = none := by
  fun_cases e u v <;> simp_all [merge]
  rcases hz with rfl | rfl
  · rfl
  · rename_i a
    cases a <;> rfl

private theorem e_long (u v : Word) (hl : 2 < u.length + v.length) :
    e u v = none := by
  fun_cases e u v <;> simp_all

private theorem e_xy (u v : Word) (a : Letter) (ha : a = x ∨ a = y)
    (he : e u v = some a) : u.length + v.length = 1 := by
  fun_cases e u v <;> simp_all [e]
  rename_i b c
  cases b <;> cases c <;> rcases ha with rfl | rfl <;> simp_all [merge]

private theorem splits_mem {u l r : Word} (h : (l, r) ∈ splits u) : l ++ r = u := by
  induction u generalizing l r with
  | nil => simpa [splits] using h
  | cons a u ih =>
    simp only [splits, List.mem_cons, List.mem_map] at h
    rcases h with h | ⟨⟨l', r'⟩, hh, hh'⟩
    · cases h
      rfl
    · cases hh'
      simpa using congrArg (a :: ·) (ih hh)

private theorem cut_mem {u v : Word} {p q : Word × Word} (h : (p, q) ∈ cutPairs u v) :
    p.1.length + p.2.length + (q.1.length + q.2.length) = u.length + v.length := by
  simp only [cutPairs, List.mem_flatMap, List.mem_map] at h
  obtain ⟨⟨l, r⟩, hl, ⟨l', r'⟩, hv, he⟩ := h
  cases he
  have hu := congrArg List.length (splits_mem hl)
  have hv := congrArg List.length (splits_mem hv)
  simp only [List.length_append] at hu hv
  change l.length + l'.length + (r.length + r'.length) = _
  omega

private theorem convolution_none {u v : Word} {p q : Word × Word}
    (h : (p, q) ∈ cutPairs u v) (hl : 2 < u.length + v.length) :
    (e p.1 p.2).bind (fun a => (e q.1 q.2).bind (mult a)) = none := by
  have hcut := cut_mem h
  cases hp : e p.1 p.2 with
  | none => rfl
  | some a =>
    cases hq : e q.1 q.2 with
    | none => rfl
    | some b =>
      cases a <;> cases b <;> simp [mult]
      have h₁ := e_xy _ _ _ (Or.inl rfl) hp
      have h₂ := e_xy _ _ _ (Or.inr rfl) hq
      omega

private theorem curvature_long (u v : Word) (hl : 2 < u.length + v.length) :
    curvature u v = 0 := by
  have h₁ : total ((barD u).map (e · v)) = 0 := by
    apply total_all_none
    simp only [List.mem_map]
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨h, hz⟩ := barD_mem ht
    exact e_with_z _ _ (Or.inl hz) (by omega)
  have h₂ : total ((barD v).map (e u)) = 0 := by
    apply total_all_none
    simp only [List.mem_map]
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨h, hz⟩ := barD_mem ht
    exact e_with_z _ _ (Or.inr hz) (by omega)
  have h₃ : total ((cutPairs u v).map fun (p, q) =>
      (e p.1 p.2).bind fun a => (e q.1 q.2).bind (mult a)) = 0 := by
    apply total_all_none
    simp only [List.mem_map]
    rintro _ ⟨⟨p, q⟩, h, rfl⟩
    exact convolution_none h hl
  simp [curvature, e_long u v hl, h₁, h₂, h₃, emit]

private theorem small_list (u : Word) (h : u.length ≤ 2) :
    u = [] ∨ (∃ a, u = [a]) ∨ (∃ a b, u = [a,b]) := by
  rcases u with _ | ⟨a, _ | ⟨b, _ | ⟨c, u⟩⟩⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl ⟨a, rfl⟩)
  · exact Or.inr (Or.inr ⟨a,b,rfl⟩)
  · simp at h

private theorem curvature_zero (u v : Word) : curvature u v = 0 := by
  by_cases hl : 2 < u.length + v.length
  · exact curvature_long u v hl
  rcases small_list u (by omega) with rfl | ⟨a, rfl⟩ | ⟨a,b,rfl⟩ <;>
    rcases small_list v (by omega) with rfl | ⟨c, rfl⟩ | ⟨c,d,rfl⟩
  all_goals simp only [List.length_nil, List.length_cons] at hl
  all_goals try omega
  all_goals (try cases a) <;> (try cases b) <;> (try cases c) <;> (try cases d) <;>
    simp [curvature, e, diff, mult, merge, optList, barD, internal, adjacent, cutPairs,
      splits, total, emit, ← Finsupp.single_add, show (1 : K) + 1 = 0 by decide]

private theorem qs_nonempty {u v t : Word} (ht : t ∈ quasiShuffle u v)
    (hne : u ≠ [] ∨ v ≠ []) : t ≠ [] := by
  cases u with
  | nil =>
    simp [quasiShuffle] at ht
    subst t
    exact hne.resolve_left (by simp)
  | cons a u =>
    cases v with
    | nil =>
      simp [quasiShuffle] at ht
      subst t
      simp
    | cons b v =>
      intro h
      subst t
      simp [quasiShuffle, List.mem_append, List.mem_map, List.mem_flatMap] at ht

private theorem e_of_long_left {u v : Word} (h : 1 < u.length) : e u v = none := by
  fun_cases e u v <;> simp_all

private theorem e_of_long_right {u v : Word} (h : 1 < v.length) : e u v = none := by
  fun_cases e u v <;> simp_all

private theorem qs_one_h {u v : Word} {a b : Letter} {t : Word}
    (ht : t ∈ quasiShuffle (a::u) (b::v)) (h : t.length = 1) : t = [Letter.h] := by
  have aux (c : Letter) (s : Word) (hs : s ≠ []) :
      (c :: s).length ≠ 1 := by
    cases s <;> simp_all
  simp only [quasiShuffle, List.mem_append, List.mem_map, List.mem_flatMap] at ht
  rcases ht with (⟨l, hl, rfl⟩ | ⟨l, hl, rfl⟩) | ⟨c, hc, l, hl, rfl⟩
  · exact (aux _ _ (qs_nonempty hl (Or.inr (by simp))) h).elim
  · exact (aux _ _ (qs_nonempty hl (Or.inl (by simp))) h).elim
  · have : c = Letter.h := by
      cases a <;> cases b <;> simp [optList, merge] at hc ⊢ <;> assumption
    subst c
    have : l = [] := by simpa using h
    simp [this]

private theorem total_append {X : Type} [DecidableEq X] (a b : List (Option X)) :
    total (a ++ b) = total a + total b := by simp [total]

private theorem prepend_projection (a : Letter) {u v : Word}
    (h : u ≠ [] ∨ v ≠ []) :
    total (((quasiShuffle u v).map (a :: ·)).map (e [])) = 0 := by
  apply total_all_none
  simp only [List.mem_map]
  rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
  apply e_of_long_right
  have hg := qs_nonempty ht h
  cases t <;> simp_all

private theorem one_projection (u v : Word) :
    total ((quasiShuffle u v).map (e [])) = emit (e u v) := by
  have swap_e (w : Word) : e [] w = e w [] := by
    rcases w with _ | ⟨_, _ | ⟨_,_⟩⟩ <;> rfl
  cases u with
  | nil => simp [quasiShuffle, total]
  | cons a u =>
    cases v with
    | nil => simp [quasiShuffle, total, swap_e]
    | cons b v =>
      rw [quasiShuffle]
      simp only [List.map_append, total_append]
      rw [prepend_projection a (Or.inr (by simp)),
        prepend_projection b (Or.inl (by simp)), zero_add, zero_add]
      rcases u with _ | ⟨i,u⟩ <;> rcases v with _ | ⟨j,v⟩
      · cases a <;> cases b <;> simp [merge, optList, quasiShuffle, e, total, emit]
      · cases he : merge a b with
        | none => simp [optList, e, total, emit]
        | some c => simpa [optList, e, emit] using
            (prepend_projection c (u := []) (v := j::v) (Or.inr (by simp)))
      · cases he : merge a b with
        | none => simp [optList, e, total, emit]
        | some c => simpa [optList, e, emit] using
            (prepend_projection c (u := i::u) (v := []) (Or.inl (by simp)))
      · cases he : merge a b with
        | none => simp [optList, e, total, emit]
        | some c => simpa [optList, e, emit] using
            (prepend_projection c (u := i::u) (v := j::v) (Or.inl (by simp)))

private theorem e_of_qs_left {a b c : Letter} {u v w t : Word}
    (ht : t ∈ quasiShuffle (a::u) (b::v)) :
    e t (c::w) = none := by
  have hn := qs_nonempty ht (Or.inl (by simp))
  rcases t with _ | ⟨d, _ | ⟨d',t⟩⟩
  · contradiction
  · have hd := qs_one_h ht (by simp)
    have hd' : d = h := congrArg (fun l : Word => l.headD x) hd
    subst d
    rcases w with _ | ⟨_,w⟩ <;> rfl
  · exact e_of_long_left (by simp)

private theorem e_of_qs_right {a b c : Letter} {u v w t : Word}
    (ht : t ∈ quasiShuffle (a::u) (b::v)) :
    e (c::w) t = none := by
  have hn := qs_nonempty ht (Or.inl (by simp))
  rcases t with _ | ⟨d, _ | ⟨d',t⟩⟩
  · contradiction
  · have hd := qs_one_h ht (by simp)
    have hd' : d = h := congrArg (fun l : Word => l.headD x) hd
    subst d
    rcases w with _ | ⟨_,w⟩
    · cases c <;> rfl
    · rfl
  · exact e_of_long_right (by simp)

private theorem associative_projection (u v w : Word) :
    assocLeft u v w = assocRight u v w := by
  have swap_e (s : Word) : e [] s = e s [] := by
    rcases s with _ | ⟨_, _ | ⟨_,_⟩⟩ <;> rfl
  rcases u with _ | ⟨a,u⟩
  · simpa [assocLeft, assocRight, quasiShuffle, total] using (one_projection v w).symm
  rcases v with _ | ⟨b,v⟩
  · simp [assocLeft, assocRight, quasiShuffle, total]
  rcases w with _ | ⟨c,w⟩
  · simpa [assocLeft, assocRight, quasiShuffle, ← swap_e, total] using one_projection (a::u) (b::v)
  have h₁ : assocLeft (a::u) (b::v) (c::w) = 0 := by
    apply total_all_none
    simp only [List.mem_map]
    rintro _ ⟨t, ht, rfl⟩
    exact e_of_qs_left ht
  have h₂ : assocRight (a::u) (b::v) (c::w) = 0 := by
    apply total_all_none
    simp only [List.mem_map]
    rintro _ ⟨t, ht, rfl⟩
    exact e_of_qs_right ht
  exact h₁.trans h₂.symm


private theorem actual_splits (u : Word) :
    splits u = (List.range (u.length+1)).map (fun i => (u.take i, u.drop i)) := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    rw [splits, ih, List.length_cons]
    conv_rhs => rw [List.range_succ_eq_map]
    simp [List.map_map, Function.comp_def]

private theorem witness_algebra : algebraLaws := by
  refine ⟨?_, ?_, ?_, ?_, fun _ _ => rfl, fun _ => rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro p q r
    funext i
    rcases i with _ | (_ | _ | _ | _) <;> simp [mulCoordinate] <;> ring
  · intro p
    constructor <;> funext i <;> rcases i with _ | (_ | _ | _ | _) <;>
      simp [mulCoordinate, unitCoordinate]
  · intro p q
    funext i
    rcases i with _ | (_ | _ | _ | _) <;> simp [mulCoordinate, diffCoordinate] <;> ring
  · intro p
    funext i
    rcases i with _ | (_ | _ | _ | _) <;> simp [diffCoordinate]
  · intro a b
    funext i
    rcases a with _ | (_ | _ | _ | _) <;> rcases b with _ | (_ | _ | _ | _) <;>
      rcases i with _ | (_ | _ | _ | _) <;>
      simp [mulCoordinate, emit, coeffMult, mult]
  · intro a
    funext i
    rcases a with _ | (_ | _ | _ | _) <;> rcases i with _ | (_ | _ | _ | _) <;>
      simp [diffCoordinate, emit, coeffDiff, diff]
  · intro a b c h
    rcases a with _ | (_ | _ | _ | _) <;> rcases b with _ | (_ | _ | _ | _) <;>
      simp [coeffMult, mult] at h <;> subst c <;> norm_num [degreeCoeff, degreeLetter]
  · intro a b h
    rcases a with _ | (_ | _ | _ | _) <;> simp [coeffDiff, diff] at h <;>
      subst b <;> norm_num [degreeCoeff, degreeLetter]
  · intro u v c h
    fun_cases e u v <;> simp_all [e, degreeWord]
    rename_i a b
    cases a <;> cases b <;> simp [e, merge] at h <;> subst c <;> decide

private noncomputable def gradeBasis (n : ℕ) : Basis (Fin n → Letter) K (TensorPower n) :=
  Basis.piTensorProduct fun _ : Fin n => Finsupp.basisSingleOne

noncomputable def tensorCoordinates : TensorBar ≃ₗ[K] (Word →₀ K) :=
  (DirectSum.congrLinearEquiv fun n => (gradeBasis n).repr) ≪≫ₗ
  (DirectSum.congrLinearEquiv fun n => finsuppLEquivDirectSum K K (Fin n → Letter)) ≪≫ₗ
  (DirectSum.sigmaLcurryEquiv K).symm ≪≫ₗ
  (finsuppLEquivDirectSum K K (Σ n, Fin n → Letter)).symm ≪≫ₗ
  Finsupp.lcongr List.equivSigmaTuple.symm (LinearEquiv.refl K K)

private theorem word_tensor_coordinates (u : Word) :
    tensorCoordinates (wordTensor u) = Finsupp.single u 1 := by
  classical
  have hb : wordTensor u = DirectSum.lof K ℕ TensorPower u.length (gradeBasis _ u.get) := by
    simp [gradeBasis, wordTensor, Finsupp.coe_basisSingleOne]
  rw [hb]
  simp only [tensorCoordinates, LinearEquiv.trans_apply, DirectSum.coe_congrLinearEquiv,
    DirectSum.lmap_lof, LinearEquiv.coe_coe, Basis.repr_self, finsuppLEquivDirectSum_single]
  have hsig : (DirectSum.sigmaLcurryEquiv K).symm
      (DirectSum.lof K ℕ (fun n => ⨁ _ : Fin n → Letter, K) u.length
        (DirectSum.lof K (Fin u.length → Letter) (fun _ => K) u.get 1)) =
      DirectSum.lof K (Σ n, Fin n → Letter) (fun _ => K) ⟨u.length,u.get⟩ 1 := by
    change DFinsupp.sigmaUncurry (δ := fun n (_ : Fin n → Letter) => K)
      (DFinsupp.single u.length (DFinsupp.single u.get 1)) =
        DFinsupp.single ⟨u.length, u.get⟩ 1
    exact DFinsupp.sigmaUncurry_single ..
  rw [hsig, finsuppLEquivDirectSum_symm_lof, Finsupp.lcongr_single]
  simp

private noncomputable def barBasis : Basis Word K TensorBar :=
  Finsupp.basisSingleOne.map tensorCoordinates.symm

private theorem barBasis_apply (u : Word) : barBasis u = wordTensor u := by
  apply tensorCoordinates.injective
  simp [barBasis, word_tensor_coordinates, Finsupp.coe_basisSingleOne]

private noncomputable def termBasis :
    Basis Term K ((Coeff →₀ K) ⊗[K] (TensorBar ⊗[K] TensorBar)) :=
  Finsupp.basisSingleOne.tensorProduct (barBasis.tensorProduct barBasis)

private theorem term_tensor_coordinates (a : Coeff) (u v : Word) :
    termBasis.repr (termTensor a u v) = Finsupp.single (a,u,v) 1 := by
  have hb : termTensor a u v = termBasis (a,u,v) := by
    simp [termBasis, termTensor, barBasis_apply, Finsupp.coe_basisSingleOne, wordTensor]
  rw [hb, Basis.repr_self]

@[simp] private theorem operator_apply_basis (f : Coeff → Word → Word → List Term)
    (a : Coeff) (u v : Word) :
    operator f (Finsupp.single (a,u,v) 1) = total ((f a u v).map some) := by
  simp [operator]

private theorem square_calculation :
    (let witness : Term →₀ K := Finsupp.single (none, [x], [y]) 1
     printed (printed witness) = Finsupp.single (some z, [], []) 1 ∧
     printed (printed witness) ≠ 0 ∧ corrected (corrected witness) = 0) := by
  dsimp
  have h : (1 : K) + 1 = 0 := by decide
  simp [printed, corrected, printedTerms, mixedTerms, coeffMult, coeffDiff, mult,
    merge, diff, cutPairs, splits, e, optList, barD, internal, adjacent, total, emit,
    ← Finsupp.single_add, h]

end OMAProof315537

theorem OMA.solution : type_of% @OMA.S_mo_315537.main :=
  ⟨OMAProof315537.witness_algebra, OMAProof315537.curvature_zero, OMAProof315537.associative_projection,
    OMAProof315537.actual_splits, ⟨Finsupp.linearEquivFunOnFinite _ _ _, fun _ _ => rfl⟩,
    ⟨OMAProof315537.tensorCoordinates, OMAProof315537.word_tensor_coordinates⟩,
    ⟨OMAProof315537.termBasis.repr, OMAProof315537.term_tensor_coordinates⟩,
    OMAProof315537.square_calculation⟩
