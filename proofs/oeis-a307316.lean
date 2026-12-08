import OMAStatements.S_oeis_a307316

namespace OMA.S_oeis_a307316.Blowup
open MvPolynomial
abbrev QQ (m : ℕ) := Poly m ⧸ momentumRelations m
noncomputable def left {m} (p : Pair m) := (Finset.card_eq_two.mp p.2).choose
noncomputable def right {m} (p : Pair m) := (Finset.card_eq_two.mp p.2).choose_spec.choose
lemma ends {m} (p : Pair m) : left p ≠ right p ∧ p.1 = {left p, right p} := (Finset.card_eq_two.mp p.2).choose_spec.choose_spec
def pairOf {m} (i j : Fin m) (h : i ≠ j) : Pair m := ⟨{i,j},by simp [h]⟩
noncomputable def edge {m} (i j : Fin m) : Poly m := if h : i = j then 0 else X (pairOf i j h)
lemma edge_symm {m} (i j : Fin m) : edge i j = edge j i := by
  by_cases h : i = j
  · rw [h]
  · rw [edge,dif_neg h,edge,dif_neg (Ne.symm h)]; congr 1; exact Subtype.ext (Finset.pair_comm i j)
lemma oriented {m} {i j : Fin m} {p : Pair m} (h : p.1 = {i,j}) : (left p = i ∧ right p = j) ∨ (left p = j ∧ right p = i) := by
  have h' := (ends p).2.symm.trans h; have hl := (ends p).1; have hh := Finset.ext_iff.mp h'
  have h1 := hh (left p); have h2 := hh (right p); simp at h1 h2; grind
noncomputable def fromPair {k m} (f : Fin k → Fin m) (p : Pair k) := edge (f (left p)) (f (right p))
lemma from_repr {k m} (f : Fin k → Fin m) (p : Pair k) (a b : Fin k) (h : p.val = {a,b}) : fromPair f p = edge (f a) (f b) := by
  rcases oriented h with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;> simp only [fromPair,ha,hb]
  exact edge_symm ..
abbrev GE {n} (G : LabeledGraphs n) := (p : Pair G.1) × Fin (G.2.1 p)
noncomputable def src {n} (G : LabeledGraphs n) (e : GE G) := left e.1
noncomputable def dst {n} (G : LabeledGraphs n) (e : GE G) := right e.1
noncomputable def gterm {n k} (G : LabeledGraphs n) (f : Fin G.1 → Fin k) : Poly k := ∏ e : GE G, edge (f (src G e)) (f (dst G e))
noncomputable def gsum {n} (G : LabeledGraphs n) (k : ℕ) : Poly k := ∑ f, gterm G f
lemma grouped {n k} (G : LabeledGraphs n) (f : Fin G.1 → Fin k) : gterm G f = ∏ p, fromPair f p ^ G.2.1 p := by simp [gterm,Fintype.prod_sigma,src,dst,fromPair]
noncomputable def pairEquiv {k m} (u : Fin k ≃ Fin m) : Pair k ≃ Pair m where
  toFun := mapPair u
  invFun := mapPair u.symm
  left_inv := by intro p; ext; simp [mapPair]
  right_inv := by intro p; ext; simp [mapPair]
lemma gsum_iso {n} {G H : LabeledGraphs n} (u : Fin G.1 ≃ Fin H.1) (h : ∀ p, H.2.1 (mapPair u p) = G.2.1 p) (m : ℕ) : gsum G m = gsum H m := by
  apply Fintype.sum_equiv (u.arrowCongr (Equiv.refl (Fin m))); intro f; rw [grouped,grouped]; apply Fintype.prod_equiv (pairEquiv u); intro p
  change _ = fromPair _ (mapPair u p) ^ H.2.1 (mapPair u p)
  rw [h,from_repr _ _ (u (left p)) (u (right p)) (by change p.val.map _ = _; rw [(ends p).2]; simp)]; simp [fromPair]
noncomputable def U {n} (m : ℕ) : UnlabeledGraphs n → QQ m := Quot.lift (fun G => (momentumRelations m).mkQ (gsum G m)) (by rintro G H ⟨u,h⟩; rw [gsum_iso u h m])
lemma row_edge {m} (i : Fin m) : rowSum m i = ∑ j, edge i j := by
  classical
  unfold rowSum; rw [← Finset.sum_filter]
  have h0 : (∑ j ∈ Finset.univ.filter (fun j : Fin m => j ≠ i), edge i j) = ∑ j, edge i j := by
    apply Finset.sum_subset (Finset.filter_subset ..); intro j _ hj; have : j = i := by simpa using hj
    simp [this,edge]
  rw [← h0]; symm; apply Finset.sum_bij (fun j hj => pairOf i j (Ne.symm (Finset.mem_filter.mp hj).2))
  · intro j hj; simp [pairOf]
  · intro j hj k hk he
    have h : ({i,j} : Finset (Fin m)) = {i,k} := congrArg Subtype.val he
    have h1 : j ∈ ({i,k} : Finset (Fin m)) := by rw [← h]; simp
    simpa [(Finset.mem_filter.mp hj).2] using h1
  · intro p hp; have hi := (Finset.mem_filter.mp hp).2; rw [(ends p).2] at hi; have ne := (ends p).1
    rcases Finset.mem_insert.mp hi with hi | hi
    · subst i; exact ⟨right p, by simp [ne.symm], Subtype.ext (ends p).2.symm⟩
    · replace hi := Finset.mem_singleton.mp hi; subst i
      exact ⟨left p, by simp [ne], Subtype.ext (by simpa only [pairOf, Finset.pair_comm (right p)] using (ends p).2.symm)⟩
  · intro j hj; simp [edge, Ne.symm (Finset.mem_filter.mp hj).2]
lemma reconstruct {E : Type} [Fintype E] {n k} (a b : E → Fin k) (hd : ∀ e, a e ≠ b e) (hn : Fintype.card E = n) (hfull : ∀ v, ∃ e, a e = v ∨ b e = v) :
    (∃ G : LabeledGraphs n, ∀ m, (∑ f : Fin k → Fin m, ∏ e, edge (f (a e)) (f (b e))) = gsum G m) ∨
    (∃ v e, (a e = v ∧ b e ≠ v ∨ a e ≠ v ∧ b e = v) ∧ ∀ j, j ≠ e → a j ≠ v ∧ b j ≠ v) := by
  classical
  let l := fun e => pairOf _ _ (hd e); let w := fun p => (Finset.univ.filter (fun e => l e = p)).card
  have hdeg (v : Fin k) : (∑ p, if v ∈ p.val then w p else 0) = (Finset.univ.filter (fun e => a e = v ∨ b e = v)).card := by
    have h (p : Pair k) : (if v ∈ p.val then w p else 0) = ∑ e ∈ Finset.univ.filter (fun e => l e = p), if v ∈ (l e).val then 1 else 0 := by
      by_cases hv : v ∈ p.val <;> simp [hv,w,Finset.sum_congr rfl (fun e (he : e ∈ Finset.univ.filter (fun j => l j = p)) => congrArg (fun q : Pair k => if v ∈ q.val then 1 else 0) (Finset.mem_filter.mp he).2)]
    simp_rw [h]; rw [Finset.sum_fiberwise,Finset.card_filter]; simp [l,pairOf,eq_comm]
  by_cases h : ∀ v : Fin k, 2 ≤ ∑ p, if v ∈ p.val then w p else 0
  · left
    have htotal : ∑ p, w p = n := by simpa only [w, ← Finset.card_eq_sum_card_fiberwise (fun i _ => Finset.mem_univ (l i)),Finset.card_univ] using hn
    let G : LabeledGraphs n := ⟨k,w,htotal,h⟩
    refine ⟨G,fun m => Finset.sum_congr rfl (fun f _ => ?_)⟩; rw [grouped]; change _ = ∏ p, fromPair f p ^ w p
    calc
      _ = ∏ e, fromPair f (l e) := by congr 1; funext e; exact (from_repr f (l e) _ _ rfl).symm
      _ = ∏ p, ∏ e ∈ Finset.univ.filter (fun e => l e = p), fromPair f (l e) := by rw [Finset.prod_fiberwise]
      _ = _ := by apply Finset.prod_congr rfl; intro p _; rw [← Finset.prod_const]; apply Finset.prod_congr rfl; intro e he; rw [(Finset.mem_filter.mp he).2]
  · right; push_neg at h; obtain ⟨v,hv⟩ := h; let s := Finset.univ.filter (fun e => a e = v ∨ b e = v)
    have hs : s.Nonempty := (hfull v).imp fun e he => Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩
    rw [hdeg] at hv
    obtain ⟨e,he⟩ := Finset.card_eq_one.mp (show s.card = 1 by have := hs.card_pos; change s.card < 2 at hv; omega)
    have hle : a e = v ∨ b e = v := (Finset.mem_filter.mp (show e ∈ s by simp [he])).2
    refine ⟨v,e,by have := hd e; grind,?_⟩
    intro j hj; have hj' : j ∉ s := by simpa [he] using hj
    simpa [s] using hj'
lemma leaf_hom_zero {E V T R : Type} [Fintype E] [Fintype V] [DecidableEq V] [Fintype T] [CommSemiring R] (a b : E → V) (x : T → T → R) (hs : ∀ i j, x i j = x j i) (hr : ∀ i, ∑ j, x i j = 0)
    (v : V) (e : E) (hleaf : a e = v ∧ b e ≠ v ∨ a e ≠ v ∧ b e = v) (hrest : ∀ e', e' ≠ e → a e' ≠ v ∧ b e' ≠ v) : (∑ f : V → T, ∏ j, x (f (a j)) (f (b j))) = 0 := by
  classical
  let A := Equiv.funSplitAt v T
  rw [← Equiv.sum_comp A.symm, Fintype.sum_prod_type, Finset.sum_comm]; apply Finset.sum_eq_zero; intro g _
  let z (i : T) (j : E) := x (A.symm (i,g) (a j)) (A.symm (i,g) (b j)); change (∑ i, ∏ j, z i j) = 0
  by_cases hT : Nonempty T
  · let i₀ := hT.some
    have hprod (i : T) : (∏ j, z i j) = z i e * ∏ j ∈ Finset.univ.erase e, z i₀ j := by
      rw [← Finset.mul_prod_erase Finset.univ (z i) (Finset.mem_univ e)]; congr 1; apply Finset.prod_congr rfl; intro j hj
      obtain ⟨h1,h2⟩ := hrest j (Finset.mem_erase.mp hj).1; simp [z,A,h1,h2]
    simp_rw [hprod]; rw [← Finset.sum_mul]; suffices (∑ i, z i e) = 0 by rw [this, zero_mul]
    rcases hleaf with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · simpa [z,A,h1,h2,fun i => hs i (g ⟨b e,h2⟩)] using hr (g ⟨b e,h2⟩)
    · simpa [z,A,h1,h2] using hr (g ⟨a e,h1⟩)
  · have : IsEmpty T := not_nonempty_iff.mp hT; simp
lemma hom_span {m n : ℕ} {E : Type} [Fintype E] {k} (a b : E → Fin k) (hn : Fintype.card E = n) (hfull : ∀ v, ∃ e, a e = v ∨ b e = v) : (momentumRelations m).mkQ (∑ f : Fin k → Fin m, ∏ e, edge (f (a e)) (f (b e))) ∈ Submodule.span ℚ (Set.range (@U n m)) := by
  classical
  by_cases hd : ∀ e, a e ≠ b e
  · rcases reconstruct a b hd hn hfull with ⟨G,hG⟩ | ⟨v,e,he,hr⟩
    · rw [hG]; exact Submodule.subset_span (Set.mem_range_self (f := @U n m) (Quot.mk _ G))
    · let q := Ideal.Quotient.mk (momentumIdeal m)
      have hrow (i : Fin m) : (∑ j, q (edge i j)) = 0 := by rw [← map_sum, ← row_edge]; exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self i))
      have h0 := leaf_hom_zero a b (fun i j => q (edge i j)) (fun i j => congrArg q (edge_symm i j)) hrow v e he hr
      simp_rw [← map_prod, ← map_sum] at h0
      have hz : (momentumRelations m).mkQ (∑ f : Fin k → Fin m, ∏ e, edge (f (a e)) (f (b e))) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr (Ideal.Quotient.eq_zero_iff_mem.mp h0)
      rw [hz]; exact Submodule.zero_mem _
  · push_neg at hd; obtain ⟨e,he⟩ := hd
    have h0 (f : Fin k → Fin m) : (∏ j, edge (f (a j)) (f (b j))) = 0 := Finset.prod_eq_zero (Finset.mem_univ e) (by simp [he,edge]); simp [h0]
lemma span_of_homs {D W : Type} [Fintype D] {m : ℕ} [AddCommGroup W] [Module ℚ W] (F : (D → Fin m) → W) (S : Submodule ℚ W) (hr : ∀ e : Equiv.Perm (Fin m), ∀ l, F (e ∘ l) = F l)
    (hh : ∀ k (a : D → Fin k), Function.Surjective a → (∑ f : Fin k → Fin m, F (f ∘ a)) ∈ S) (l : D → Fin m) : F l ∈ S := by
  classical
  have aux (k : ℕ) (a : D → Fin k) (ha : Function.Surjective a) (f : Fin k → Fin m) : F (f ∘ a) ∈ S := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      have red (g : Fin k → Fin m) (hg : ¬Function.Injective g) : F (g ∘ a) ∈ S := by
        let p := Set.rangeFactorization g; have hp : Function.Surjective p := Set.rangeFactorization_surjective; let e := Fintype.equivFin (Set.range g)
        have hsmall : Fintype.card (Set.range g) < k := by
          have := Fintype.card_lt_of_surjective_not_injective p hp (show ¬Function.Injective p from fun h => hg fun i j hij => h (Subtype.ext hij)); simpa using this
        have h := ih _ hsmall (e ∘ p ∘ a) (e.surjective.comp (hp.comp ha)) (Subtype.val ∘ e.symm); simpa [Function.comp_def,e,p] using h
      by_cases hf : Function.Injective f
      · let t := Finset.univ.filter (Function.Injective (α := Fin k) (β := Fin m))
        have hrest : (∑ g ∈ Finset.univ \ t, F (g ∘ a)) ∈ S := S.sum_mem fun g hg => red g (by simpa [t] using (Finset.mem_sdiff.mp hg).2)
        have hsum := S.sub_mem (hh k a ha) hrest
        rw [← Finset.sum_sdiff (s₁ := t) (s₂ := Finset.univ) (Finset.subset_univ _) (f := fun g => F (g ∘ a)), add_sub_cancel_left] at hsum
        have eqf (g) (hg : g ∈ t) : F (g ∘ a) = F (f ∘ a) := by
          obtain ⟨e, he⟩ := Equiv.Perm.exists_extending_pair f g hf (Finset.mem_filter.mp hg).2
          rw [← hr e (f ∘ a)]; congr 1; funext v; exact (he (a v)).symm
        rw [Finset.sum_congr rfl eqf, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℚ] at hsum
        have hp : (t.card : ℚ) ≠ 0 := by exact_mod_cast Finset.card_ne_zero.mpr ⟨f,Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩⟩
        simpa [smul_smul,hp] using S.smul_mem (t.card : ℚ)⁻¹ hsum
      · exact red f hf
  let u := Fintype.equivFin (Set.range l)
  have h := aux _ (u ∘ Set.rangeFactorization l) (u.surjective.comp Set.rangeFactorization_surjective) (Subtype.val ∘ u.symm); simpa [Function.comp_def,u] using h
noncomputable def av (m : ℕ) : Poly m →ₗ[ℚ] Poly m := (Fintype.card (Equiv.Perm (Fin m)) : ℚ)⁻¹ • ∑ e : Equiv.Perm (Fin m), (rename (R := ℚ) (mapPair e)).toLinearMap
lemma av_fixed {m} (p : Poly m) (hp : ∀ u : Equiv.Perm (Fin m), rename (mapPair u) p = p) : av m p = p := by
  classical
  simp only [av, LinearMap.smul_apply, LinearMap.sum_apply, AlgHom.toLinearMap_apply, hp, Finset.sum_const, Finset.card_univ]; rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, inv_mul_cancel₀, one_smul]; positivity
lemma av_class {m} {p : Poly m} (hp : p ∈ (⨅ e : Equiv.Perm (Fin m), (momentumRelations m).comap ((rename (R := ℚ) (mapPair e)).toLinearMap - LinearMap.id))) : (momentumRelations m).mkQ (av m p) = (momentumRelations m).mkQ p := by
  classical
  rw [Submodule.mem_iInf] at hp
  have he (e : Equiv.Perm (Fin m)) : (momentumRelations m).mkQ (rename (mapPair e) p) = (momentumRelations m).mkQ p := (Submodule.Quotient.eq _).mpr (hp e)
  simp only [av, LinearMap.smul_apply, LinearMap.sum_apply, AlgHom.toLinearMap_apply, map_smul, map_sum, he, Finset.sum_const, Finset.card_univ]; rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, inv_mul_cancel₀, one_smul]; positivity
lemma ren_ren {m} (u v : Equiv.Perm (Fin m)) (p : Poly m) : rename (mapPair u) (rename (mapPair v) p) = rename (mapPair (u*v)) p := by rw [rename_rename]; congr 2; ext q i; simp [mapPair]; rfl
lemma av_ren {m} (u : Equiv.Perm (Fin m)) (p : Poly m) : av m (rename (mapPair u) p) = av m p := by
  classical
  simp only [av, LinearMap.smul_apply, LinearMap.sum_apply, AlgHom.toLinearMap_apply, ren_ren]; congr 1; exact Equiv.sum_comp (Equiv.mulRight u) (fun v => rename (mapPair v) p)
lemma ren_edge {m} (u : Equiv.Perm (Fin m)) (i j : Fin m) : rename (mapPair u) (edge i j) = edge (u i) (u j) := by
  by_cases h : i = j
  · subst j; simp [edge]
  · rw [edge,dif_neg h,edge,dif_neg (u.injective.ne h),rename_X]; congr 1; apply Subtype.ext; simp [mapPair,pairOf]
lemma hom_fixed {E V : Type} [Fintype E] [Fintype V] [DecidableEq V] {m : ℕ} (a b : E → V) (u : Equiv.Perm (Fin m)) : rename (mapPair u) (∑ f : V → Fin m, ∏ e, edge (f (a e)) (f (b e))) = ∑ f : V → Fin m, ∏ e, edge (f (a e)) (f (b e)) := by
  simp only [map_sum,map_prod,ren_edge]; exact Equiv.sum_comp ((Equiv.refl V).arrowCongr u) (fun f => ∏ e, edge (f (a e)) (f (b e)))
lemma hom_mem {E V : Type} [Fintype E] [Fintype V] [DecidableEq V] {m : ℕ} (a b : E → V) : (momentumRelations m).mkQ (∑ f : V → Fin m, ∏ e, edge (f (a e)) (f (b e))) ∈ invariantDegree m (Fintype.card E) := by
  refine ⟨_,⟨?_,?_⟩,rfl⟩
  · apply Submodule.sum_mem; intro f _
    have hh (e : E) : (edge (f (a e)) (f (b e))).IsHomogeneous 1 := by unfold edge; split; exact isHomogeneous_zero ..; exact isHomogeneous_X ..
    simpa using IsHomogeneous.prod Finset.univ (fun e => edge (f (a e)) (f (b e))) (fun _ => 1) (fun e _ => hh e)
  · change _ ∈ ⨅ e : Equiv.Perm (Fin m), (momentumRelations m).comap ((rename (R := ℚ) (mapPair e)).toLinearMap - LinearMap.id)
    rw [Submodule.mem_iInf]; intro e; change rename _ _ - _ ∈ momentumRelations m; rw [hom_fixed,LinearMap.id_apply,sub_self]; exact Submodule.zero_mem _
lemma mono_span {m n} (d : Pair m →₀ ℕ) (hd : d.degree = n) : (momentumRelations m).mkQ (av m (monomial d 1)) ∈ Submodule.span ℚ (Set.range (@U n m)) := by
  classical
  let S := Submodule.span ℚ (Set.range (@U n m)); let A := (momentumRelations m).mkQ.comp (av m); let E := (p : Pair m) × Fin (d p)
  let F (l : E ⊕ E → Fin m) := A (∏ e : E, edge (l (.inl e)) (l (.inr e)))
  have h₁ (u : Equiv.Perm (Fin m)) (l) : F (u ∘ l) = F l := by
    simpa only [map_prod,ren_edge,F,A,LinearMap.comp_apply,Function.comp_apply] using congrArg (momentumRelations m).mkQ (av_ren u (∏ e : E, edge (l (.inl e)) (l (.inr e))))
  have h₂ (k) (a : E ⊕ E → Fin k) (ha : Function.Surjective a) : (∑ f : Fin k → Fin m, F (f ∘ a)) ∈ S := by
    unfold F; rw [← map_sum]; change (momentumRelations m).mkQ (av m _) ∈ S
    simp only [Function.comp_apply]
    rw [av_fixed _ (hom_fixed (m := m) (fun e : E => a (.inl e)) (fun e : E => a (.inr e)))]
    apply hom_span (a ∘ Sum.inl) (a ∘ Sum.inr)
    · simpa [E,Finsupp.degree_eq_sum] using hd
    · intro v; obtain ⟨e,he⟩ := ha v; cases e with
      | inl e => exact ⟨_,Or.inl he⟩
      | inr e => exact ⟨_,Or.inr he⟩
  have h := span_of_homs F S h₁ h₂ (Sum.elim (fun e => left e.1) (fun e => right e.1))
  change A (∏ e : E, edge (left e.1) (right e.1)) ∈ S at h
  have ends_edge (p : Pair m) : edge (left p) (right p) = X p := by rw [edge,dif_neg (ends p).1]; congr 1; exact Subtype.ext (ends p).2.symm
  simp_rw [ends_edge] at h; rw [Fintype.prod_sigma] at h; simp only [Finset.prod_const, Finset.card_univ,Fintype.card_fin] at h
  change A (monomial d 1) ∈ S; convert h using 2; rw [monomial_eq]; simp [Finsupp.prod_fintype]
lemma span_eq (m n : ℕ) : Submodule.span ℚ (Set.range (@U n m)) = invariantDegree m n := by
  apply le_antisymm
  · rw [Submodule.span_le]; rintro _ ⟨q,rfl⟩; induction q using Quot.inductionOn with
    | _ G =>
      have h : Fintype.card (GE G) = n := by simpa [GE] using G.2.2.1
      have hh := hom_mem (m := m) (src G) (dst G); rw [h] at hh; exact hh
  · rintro _ ⟨p,⟨hd,hp⟩,rfl⟩
    rw [← av_class hp, ← MvPolynomial.support_sum_monomial_coeff p, map_sum, map_sum]; apply Submodule.sum_mem; intro a ha
    have ha' : a.degree = n := by rw [Finsupp.degree_eq_weight_one]; exact hd (mem_support_iff.mp ha)
    rw [show monomial a (coeff a p) = (coeff a p) • monomial a (1 : ℚ) from by rw [← map_smul]; simp, map_smul, map_smul]
    exact Submodule.smul_mem _ _ (mono_span a ha')

noncomputable def rep {n} (G : LabeledGraphs n) : Pair G.1 →₀ ℕ := Finsupp.equivFunOnFinite.symm G.2.1
lemma rep_eval {n} (G : LabeledGraphs n) (p : Pair G.1) : rep G p = G.2.1 p := rfl
lemma exp_perm {n k} (H : LabeledGraphs n) (u : Fin H.1 ≃ Fin k) (p : Pair H.1) : (∑ e : GE H, Finsupp.single (mapPair u e.1) 1 : Pair k →₀ ℕ) (mapPair u p) = H.2.1 p := by
  classical
  have hin : Function.Injective (mapPair u) := by intro s t h; apply Subtype.ext; exact Finset.map_injective _ (congrArg Subtype.val h)
  simp only [Finsupp.finsetSum_apply, Fintype.sum_sigma, Finsupp.single_apply, hin.eq_iff]; simp
lemma pair_perm {n k} (H : LabeledGraphs n) (u : Fin H.1 ≃ Fin k) (e : GE H) (h) : pairOf (u (src H e)) (u (dst H e)) h = mapPair u e.1 := by
  apply Subtype.ext; change {u (left e.1),u (right e.1)} = e.1.1.map _
  conv_rhs => rw [(ends e.1).2]
  simp
lemma surj_of_match {n} (H G : LabeledGraphs n) (f : Fin H.1 → Fin G.1) (ok : ∀ e, f (src H e) ≠ f (dst H e))
    (heq : (∑ e, Finsupp.single (pairOf _ _ (ok e)) 1) = rep G) : Function.Surjective f := by
  classical
  intro i; by_contra hi
  have hzero (q : Pair G.1) (hq : i ∈ q.1) : G.2.1 q = 0 := by
    rw [← rep_eval, ← heq, Finsupp.finsetSum_apply]; apply Finset.sum_eq_zero; intro e _; apply Finsupp.single_eq_of_ne; intro he
    have he' : q.val = {f (src H e), f (dst H e)} := congrArg Subtype.val he
    rw [he'] at hq; simp only [Finset.mem_insert,Finset.mem_singleton] at hq
    exact hq.elim (fun h => hi ⟨_,h.symm⟩) (fun h => hi ⟨_,h.symm⟩)
  have hi' := G.2.2.2 i
  simp [fun q => show (if i ∈ q.val then G.2.val q else 0) = 0 by split_ifs with h; exact hzero q h; rfl] at hi'
lemma prod_x_as_mono {E : Type} [Fintype E] {m : ℕ} (l : E → Pair m) : (∏ e, (X (l e) : Poly m)) = monomial (∑ e, Finsupp.single (l e) 1) 1 := by
  classical
  induction (Finset.univ : Finset E) using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, X, monomial_mul]; simp
lemma gterm_ok {n k} (G : LabeledGraphs n) (f : Fin G.1 → Fin k) (ok : ∀ e, f (src G e) ≠ f (dst G e)) : gterm G f = monomial (∑ e, Finsupp.single (pairOf _ _ (ok e)) 1) 1 := by
  have h (e : GE G) : edge (f (src G e)) (f (dst G e)) = X (pairOf _ _ (ok e)) := dif_neg (ok e)
  simp only [gterm,h]; exact prod_x_as_mono _
lemma gterm_bad {n k} (G : LabeledGraphs n) (f : Fin G.1 → Fin k) (bad : ¬∀ e, f (src G e) ≠ f (dst G e)) : gterm G f = 0 := by
  classical
  push_neg at bad; obtain ⟨e, he⟩ := bad; exact Finset.prod_eq_zero (Finset.mem_univ e) (by simp [edge,he])
lemma coeff_off {n} (H G : LabeledGraphs n) (hk : H.1 ≤ G.1) (hd : (Quot.mk _ H : UnlabeledGraphs n) ≠ Quot.mk _ G) : coeff (rep G) (gsum H G.1) = 0 := by
  classical
  rw [gsum, coeff_sum]; apply Finset.sum_eq_zero; intro f _; by_cases ok : ∀ e, f (src H e) ≠ f (dst H e)
  · rw [gterm_ok H f ok, coeff_monomial]; split_ifs with heq
    · exfalso
      have hf := surj_of_match H G f ok heq; have hcard := Fintype.card_le_of_surjective f hf; simp at hcard
      have hb : Function.Bijective f := (Fintype.bijective_iff_surjective_and_card f).mpr ⟨hf,by simpa using le_antisymm hk hcard⟩
      let u := Equiv.ofBijective f hb
      have hp (e : GE H) : pairOf _ _ (ok e) = mapPair u e.1 := pair_perm H u e (ok e)
      simp_rw [hp] at heq
      apply hd; apply Quot.sound; refine ⟨u, fun p => ?_⟩; rw [← rep_eval, ← heq]; exact exp_perm H u p
    · rfl
  · simp [gterm_bad H f ok]
lemma coeff_diag {n} (G : LabeledGraphs n) : 0 < coeff (rep G) (gsum G G.1) := by
  classical
  rw [gsum,coeff_sum]; apply Finset.sum_pos'
  · intro f hf; by_cases ok : ∀ e, f (src G e) ≠ f (dst G e)
    · rw [gterm_ok G f ok, coeff_monomial]; split_ifs <;> norm_num
    · simp [gterm_bad G f ok]
  · refine ⟨id,Finset.mem_univ _,?_⟩; have ok (e : GE G) : id (src G e) ≠ id (dst G e) := (ends e.1).1
    rw [gterm_ok G id ok,coeff_monomial,if_pos]
    · norm_num
    · have hp (e : GE G) : pairOf _ _ (ok e) = mapPair (Equiv.refl _) e.1 := pair_perm G (Equiv.refl _) e (ok e)
      simp_rw [hp]; ext p; have h := exp_perm G (Equiv.refl _) p
      rw [show mapPair (Equiv.refl _) p = p by ext; simp [mapPair]] at h; exact h

section
variable {E V T S B R : Type} [Fintype E] [Fintype V] [DecidableEq V] [Fintype T] [Fintype S] [Fintype B] [CommSemiring R]
noncomputable def homSum (a b : E → V) (x : T → T → R) := ∑ f : V → T, ∏ e, x (f (a e)) (f (b e))
def valence (a b : E → V) (v : V) := (Finset.univ.filter (fun e => a e = v)).card + (Finset.univ.filter (fun e => b e = v)).card
lemma endpoint_factors (a b : E → V) (g : V → R) : (∏ e, (g (a e) * g (b e))) = ∏ v, g v ^ valence a b v := by
  have aux (a : E → V) : (∏ e, g (a e)) = ∏ v, g v ^ (Finset.univ.filter (fun e => a e = v)).card := by
    calc
      _ = ∏ v, ∏ e ∈ Finset.univ.filter (fun e => a e = v), g (a e) := by rw [Finset.prod_fiberwise]
      _ = _ := by apply Finset.prod_congr rfl; intro v _; rw [← Finset.prod_const]; apply Finset.prod_congr rfl; intro e he; rw [(Finset.mem_filter.mp he).2]
  rw [Finset.prod_mul_distrib, aux a, aux b, ← Finset.prod_mul_distrib]; simp_rw [← pow_add]; rfl
lemma clone_sum (a b : E → V) (w : B → R) (x : T → T → R) : homSum a b (fun i j : T × B => x i.1 j.1 * (w i.2 * w j.2)) = homSum a b x * ∏ v, ∑ c, w c ^ valence a b v := by
  let F : (V → T) × (V → B) → R := fun z => ∏ e, x (z.1 (a e)) (z.1 (b e)) * (w (z.2 (a e)) * w (z.2 (b e)))
  rw [homSum, ← Equiv.sum_comp (Equiv.arrowProdEquivProdArrow V (fun _ => T) (fun _ => B)).symm]
  change (∑ z, F z) = _; rw [Fintype.sum_prod_type]
  have h (f : V → T) (g : V → B) : F (f,g) = (∏ e, x (f (a e)) (f (b e))) * ∏ v, w (g v) ^ valence a b v := by
    dsimp only [F]; rw [Finset.prod_mul_distrib]; congr 1; exact endpoint_factors a b (fun v => w (g v))
  simp_rw [h, ← Finset.mul_sum]; rw [← Finset.sum_mul]; congr 1
  exact (Fintype.prod_sum (fun v c => w c ^ valence a b v)).symm

def wt (c : Fin 3) : ℚ := if c = 0 then -2 else 1
lemma wt_sum : (∑ c, wt c) = 0 := by norm_num [wt, Fin.sum_univ_succ]
lemma wt_moment (d : ℕ) (hd : 2 ≤ d) : (∑ c, wt c ^ d) ≠ 0 := by
  simp [wt, Fin.sum_univ_succ]; intro h
  have h' : (-2 : ℚ) ^ d = -2 := by linarith
  have ha := congrArg abs h'; rw [abs_pow] at ha; norm_num at ha
  have h4 : (2 : ℚ)^2 ≤ 2^d := pow_le_pow_right₀ (by norm_num) hd
  linarith
noncomputable def pad (ι : S ↪ T) (x : S → S → R) (i j : T) : R := by
  classical
  exact if h : i ∈ Set.range ι then if h' : j ∈ Set.range ι then x h.choose h'.choose else 0 else 0
lemma pad_in (ι : S ↪ T) (x : S → S → R) (i j : S) : pad ι x (ι i) (ι j) = x i j := by
  classical
  simp only [pad, Set.mem_range_self, dif_pos]; exact congrArg₂ x (ι.injective (Set.mem_range_self i : ι i ∈ Set.range ι).choose_spec) (ι.injective (Set.mem_range_self j : ι j ∈ Set.range ι).choose_spec)
lemma pad_out_left (ι : S ↪ T) (x : S → S → R) {i : T} (h : i ∉ Set.range ι) (j : T) : pad ι x i j = 0 := by classical simp [pad,h]
lemma pad_out_right (ι : S ↪ T) (x : S → S → R) (i : T) {j : T} (h : j ∉ Set.range ι) : pad ι x i j = 0 := by classical by_cases hi : i ∈ Set.range ι <;> simp [pad,hi,h]
lemma pad_prop (ι : S ↪ T) (x : S → S → R) (hs : ∀ i j, x i j = x j i) (hz : ∀ i, x i i = 0) (hr : ∀ i, ∑ j, x i j = 0) : (∀ i j, pad ι x i j = pad ι x j i) ∧ (∀ i, pad ι x i i = 0) ∧ (∀ i, ∑ j, pad ι x i j = 0) := by
  classical
  refine ⟨?_,?_,?_⟩
  · intro i j; by_cases hi : i ∈ Set.range ι
    · by_cases hj : j ∈ Set.range ι
      · obtain ⟨s,rfl⟩ := hi; obtain ⟨t,rfl⟩ := hj; simp [pad_in,hs s t]
      · rw [pad_out_right _ _ _ hj, pad_out_left _ _ hj]
    · rw [pad_out_left _ _ hi, pad_out_right _ _ _ hi]
  · intro i; by_cases hi : i ∈ Set.range ι
    · obtain ⟨s,rfl⟩ := hi; simp [pad_in,hz]
    · exact pad_out_left _ _ hi _
  · intro i; by_cases hi : i ∈ Set.range ι
    · obtain ⟨s,rfl⟩ := hi; rw [← hr s]; exact (Fintype.sum_of_injective ι ι.injective _ _ (fun j hj => pad_out_right _ _ _ hj) (fun j => (pad_in _ _ _ _).symm)).symm
    · simp [pad_out_left ι x hi]
lemma pad_hom (a b : E → V) (hfull : ∀ v, ∃ e, a e = v ∨ b e = v) (ι : S ↪ T) (x : S → S → R) : homSum a b (pad ι x) = homSum a b x := by
  classical
  symm; apply Fintype.sum_of_injective (fun f : V → S => ι ∘ f) (fun f g h => funext fun v => ι.injective (congrFun h v))
  · intro f hf
    have hbad : ∃ v, f v ∉ Set.range ι := by by_contra! h; exact hf ⟨fun v => (h v).choose, funext fun v => (h v).choose_spec⟩
    obtain ⟨v,hv⟩ := hbad; obtain ⟨e,he⟩ := hfull v; apply Finset.prod_eq_zero (Finset.mem_univ e); rcases he with he | he
    · exact pad_out_left _ _ (he ▸ hv) _
    · exact pad_out_right _ _ _ (he ▸ hv)
  · intro f; simp [pad_in]
lemma transfer_aux {m k : ℕ} (hm : 3*k ≤ m) (x : Fin k → Fin k → Poly k) (hs : ∀ i j, x i j = x j i) (hz : ∀ i, x i i = 0) :
    ∃ y : Fin m → Fin m → Poly k, (∀ i j, y i j = y j i) ∧ (∀ i, y i i = 0) ∧ (∀ i, ∑ j, y i j = 0) ∧
     ∀ {E V : Type} [Fintype E] [Fintype V] [DecidableEq V] (a b : E → V), (∀ v, ∃ e, a e = v ∨ b e = v) → (∀ v, 2 ≤ valence a b v) → ∃ c : ℚ, c ≠ 0 ∧ homSum a b y = c • homSum a b x := by
  classical
  let w (j : Fin 3) : Poly k := C (wt j)
  have hw : ∑ j, w j = 0 := by simp [w, ← map_sum, wt_sum]
  let z (i j : Fin k × Fin 3) := x i.1 j.1 * (w i.2 * w j.2)
  have zz (i) : z i i = 0 := by simp [z,hz]
  have zs (i j) : z i j = z j i := by simp only [z, hs i.1 j.1, mul_comm (w i.2)]
  have zr (i) : ∑ j, z i j = 0 := by simp only [z,Fintype.sum_prod_type, ← mul_assoc, ← Finset.mul_sum,hw,mul_zero,Finset.sum_const_zero]
  have he : Nonempty ((Fin k × Fin 3) ↪ Fin m) := Function.Embedding.nonempty_of_card_le (by simpa [Nat.mul_comm] using hm)
  let ι := he.some; obtain ⟨h1,h2,h3⟩ := pad_prop ι z zs zz zr
  refine ⟨pad ι z,h1,h2,h3,?_⟩; intro E V _ _ _ a b full val
  refine ⟨∏ v, ∑ j, wt j ^ valence a b v,Finset.prod_ne_zero_iff.mpr (fun v _ => wt_moment _ (val v)),?_⟩; rw [pad_hom a b full]
  change homSum a b (fun i j : Fin k × Fin 3 => x i.1 j.1 * (w i.2 * w j.2)) = _
  rw [clone_sum]; simp only [w,← map_pow,← map_sum,← map_prod, smul_eq_C_mul, mul_comm]
end
lemma size_bound {n} (G : LabeledGraphs n) : G.1 ≤ n := by
  classical
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => G.2.2.2 i); rw [Finset.sum_comm] at h
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h
  have hpair (p : Pair G.1) : (∑ i : Fin G.1, if i ∈ p.val then G.2.val p else 0) = 2 * G.2.val p := by rw [← Finset.sum_filter]; simp [p.property]
  simp_rw [hpair] at h; rw [← Finset.mul_sum, G.2.2.1] at h; omega
lemma val_G {n} (G : LabeledGraphs n) (i : Fin G.1) : 2 ≤ valence (src G) (dst G) i := by
  apply (G.2.2.2 i).trans_eq; unfold valence
  rw [Finset.card_filter, Finset.card_filter, Fintype.sum_sigma, Fintype.sum_sigma, ← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro p _
  have ne := (ends p).1; by_cases ha : left p = i <;> by_cases hb : right p = i <;> simp_all [src,dst,(ends p).2,eq_comm (a := i)]
lemma full_G {n} (G : LabeledGraphs n) (i : Fin G.1) : ∃ e : GE G, src G e = i ∨ dst G e = i := by
  by_contra! h; have hv := val_G G i; simp [valence, fun e => (h e).1, fun e => (h e).2] at hv
lemma eval_edge {m} {R : Type} [CommRing R] [Algebra ℚ R] (x : Fin m → Fin m → R) (hs : ∀ i j, x i j = x j i) (hz : ∀ i, x i i = 0) (i j : Fin m) : aeval (fun p : Pair m => x (left p) (right p)) (edge i j) = x i j := by
  classical
  by_cases h : i = j
  · subst j; simp [edge,hz]
  simp only [edge, dif_neg h, aeval_X]; rcases oriented (p := pairOf i j h) rfl with h' | h' <;> rw [h'.1, h'.2]
  exact hs _ _
noncomputable def qeval {m} {R : Type} [CommRing R] [Algebra ℚ R] (x : Fin m → Fin m → R) (hs : ∀ i j, x i j = x j i) (hz : ∀ i, x i i = 0) (hr : ∀ i, ∑ j, x i j = 0) : QQ m →ₗ[ℚ] R :=
  (momentumRelations m).liftQ (aeval (fun p : Pair m => x (left p) (right p))).toLinearMap (by
    change momentumIdeal m ≤ RingHom.ker (aeval (fun p : Pair m => x (left p) (right p))).toRingHom
    apply Ideal.span_le.mpr; rintro _ ⟨i,rfl⟩; change aeval _ (rowSum m i) = 0; simp [row_edge, eval_edge x hs hz, hr])
lemma transfer {n m} (hm : 3*n ≤ m) (G : LabeledGraphs n) : ∃ L : QQ m →ₗ[ℚ] Poly G.1, ∀ H : LabeledGraphs n, ∃ c : ℚ, c ≠ 0 ∧ L ((momentumRelations m).mkQ (gsum H m)) = c • gsum H G.1 := by
  have hk : 3*G.1 ≤ m := by have := size_bound G; omega
  obtain ⟨y,hs,hz,hr,ht⟩ := transfer_aux hk edge edge_symm (fun i => by simp [edge])
  refine ⟨qeval y hs hz hr,fun H => ?_⟩
  obtain ⟨c,hc,h⟩ := ht (src H) (dst H) (full_G H) (val_G H)
  refine ⟨c,hc,?_⟩
  change aeval (fun p : Pair m => y (left p) (right p)) (gsum H m) = _
  simp only [gsum,gterm,map_sum,map_prod,eval_edge y hs hz]; exact h
lemma li_of_probes {I W : Type} [AddCommGroup W] [Module ℚ W] (v : I → W) (s : I → ℕ) (h : ∀ i, ∃ l : W →ₗ[ℚ] ℚ, l (v i) ≠ 0 ∧ ∀ j, s j ≤ s i → j ≠ i → l (v j) = 0) : LinearIndependent ℚ v := by
  classical
  rw [linearIndependent_iff]; intro c hc; by_contra hn; obtain ⟨i,hi,hmax⟩ := Finset.exists_max_image c.support s (Finsupp.support_nonempty_iff.mpr hn)
  obtain ⟨l,hnz,ho⟩ := h i; have hl := congrArg l hc
  simp only [Finsupp.linearCombination_apply,Finsupp.sum,map_sum,map_smul,map_zero] at hl; rw [Finset.sum_eq_single i] at hl
  · exact (mul_ne_zero (Finsupp.mem_support_iff.mp hi) hnz) hl
  · intro j hj hne; simp [ho j (hmax j hj) hne]
  · exact fun hi' => (hi' hi).elim
lemma independent {n m} (hm : 3*n ≤ m) : LinearIndependent ℚ (@U n m) := by
  classical
  let out (q : UnlabeledGraphs n) : LabeledGraphs n := Quot.out q
  have hout (q : UnlabeledGraphs n) : (Quot.mk _ (out q) : UnlabeledGraphs n) = q := Quot.out_eq _
  have hval (q : UnlabeledGraphs n) : U m q = (momentumRelations m).mkQ (gsum (out q) m) := congrArg (@U n m) (hout q).symm
  apply li_of_probes (@U n m) (fun q => (out q).1); intro q; obtain ⟨L,hL⟩ := transfer hm (out q)
  refine ⟨(lcoeff ℚ (rep (out q))).comp L,?_,?_⟩
  · obtain ⟨c,hc,h⟩ := hL (out q); simp only [hval,LinearMap.comp_apply,h,lcoeff_apply,coeff_smul,smul_eq_mul]; exact mul_ne_zero hc (coeff_diag _).ne'
  · intro j hj hjq; obtain ⟨c,hc,h⟩ := hL (out j)
    have hne : (Quot.mk _ (out j) : UnlabeledGraphs n) ≠ Quot.mk _ (out q) := fun he => hjq ((hout j).symm.trans (he.trans (hout q)))
    simp only [hval,LinearMap.comp_apply,h,lcoeff_apply,coeff_smul,coeff_off _ _ hj hne,smul_zero]
end OMA.S_oeis_a307316.Blowup

open OMA.S_oeis_a307316.Blowup

theorem OMA.solution : type_of% @OMA.S_oeis_a307316.main := by
  intro n; refine ⟨3*n, fun m hm => ?_⟩
  exact (congrArg (fun S : Submodule ℚ (QQ m) => Module.finrank ℚ S) (span_eq m n).symm).trans (Module.finrank_eq_nat_card_basis (Module.Basis.span (independent hm)))
