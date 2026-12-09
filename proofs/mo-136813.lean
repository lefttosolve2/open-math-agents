import OMAStatements.S_mo_136813

namespace OMA.P_mo_136813
open OMA.S_mo_136813

/-! ### Part 1: General Wallman Ultracoproduct (No Separating Base Required) -/

private theorem maxFilter_ext {I : Type} {X : I → TopSpace} {U : Ultrafilter I}
    {p q : MaxFilter X U} (h : ∀ F, p.mem F ↔ q.mem F) : p = q := by
  cases p; cases q; congr; funext F; exact propext (h F)

private theorem maxFilter_prime {I : Type} {X : I → TopSpace} {U : Ultrafilter I}
    (p : MaxFilter X U) {F G : ClosedFam X} (h : p.mem (famJoin F G)) : p.mem F ∨ p.mem G :=
  match Classical.em (p.mem F) with
  | Or.inl hF => Or.inl hF
  | Or.inr hnF =>
    match Classical.em (p.mem G) with
    | Or.inl hG => Or.inr hG
    | Or.inr hnG =>
      let ⟨H1, hH1, hbot1⟩ := p.maximal F hnF
      let ⟨H2, hH2, hbot2⟩ := p.maximal G hnG
      have hmem : p.mem (famMeet (famJoin F G) (famMeet H1 H2)) :=
        p.meet_mem h (p.meet_mem hH1 hH2)
      have heq : latEq U (famMeet (famJoin F G) (famMeet H1 H2)) famBot :=
        U.upward (U.inter_mem hbot1 hbot2) fun _ ⟨hi1, hi2⟩ x =>
          ⟨fun ⟨hfg, h1, h2⟩ => hfg.elim (fun hf => (hi1 x).mp ⟨hf, h1⟩) (fun hg => (hi2 x).mp ⟨hg, h2⟩),
           False.elim⟩
      False.elim (p.bot_not_mem (p.respects heq hmem))

private theorem maxFilter_join_iff {I : Type} {X : I → TopSpace} {U : Ultrafilter I}
    (p : MaxFilter X U) (F G : ClosedFam X) : p.mem (famJoin F G) ↔ p.mem F ∨ p.mem G :=
  ⟨maxFilter_prime p, fun h => h.elim
    (fun hF => p.upward hF (U.upward U.univ_mem fun _ _ _ => Or.inl))
    (fun hG => p.upward hG (U.upward U.univ_mem fun _ _ _ => Or.inr))⟩

private def wallmanSpace {I : Type} (X : I → TopSpace) (U : Ultrafilter I) : TopSpace where
  X := MaxFilter X U
  IsClosed S := ∃ C : ClosedFam X → Prop, ∀ p, S p ↔ ∀ F, C F → p.mem F
  closed_empty := ⟨fun F => F = famBot, fun p =>
    ⟨False.elim, fun h => p.bot_not_mem (h famBot rfl)⟩⟩
  closed_univ := ⟨fun _ => False, fun _ => ⟨fun _ _ h => False.elim h, fun _ => trivial⟩⟩
  closed_union := fun {S1 _S2} ⟨C1, hC1⟩ ⟨C2, hC2⟩ =>
    ⟨fun H => ∃ F G, C1 F ∧ C2 G ∧ H = famJoin F G, fun p =>
      ⟨fun h _ ⟨F, G, h1, h2, hH⟩ => hH ▸ (maxFilter_join_iff p F G).mpr
        (h.elim (fun hS1 => Or.inl ((hC1 p).mp hS1 F h1)) (fun hS2 => Or.inr ((hC2 p).mp hS2 G h2))),
       fun hall => match Classical.em (S1 p) with
         | Or.inl h1 => Or.inl h1
         | Or.inr hn1 =>
           have hex : ∃ F, C1 F ∧ ¬ p.mem F := Classical.byContradiction fun hno =>
             hn1 ((hC1 p).mpr fun F hF => Classical.byContradiction fun hnp => hno ⟨F, hF, hnp⟩)
           let ⟨F, hCF, hnpF⟩ := hex
           Or.inr ((hC2 p).mpr fun G hCG =>
             ((maxFilter_join_iff p F G).mp (hall (famJoin F G) ⟨F, G, hCF, hCG, rfl⟩)).resolve_left hnpF)⟩⟩
  closed_inter := fun {_S1 _S2} ⟨C1, hC1⟩ ⟨C2, hC2⟩ =>
    ⟨fun F => C1 F ∨ C2 F, fun p =>
      ⟨fun ⟨h1, h2⟩ F h => h.elim ((hC1 p).mp h1 F) ((hC2 p).mp h2 F),
       fun h => ⟨(hC1 p).mpr fun F h1 => h F (Or.inl h1), (hC2 p).mpr fun F h2 => h F (Or.inr h2)⟩⟩⟩
  closed_sInter := fun 𝒮 h𝒮 =>
    ⟨fun F => ∃ S, 𝒮 S ∧ ∀ p, S p → p.mem F, fun p =>
      ⟨fun hall _ ⟨S, hS, hSF⟩ => hSF p (hall S hS),
       fun hall S hS =>
         let ⟨_, hC⟩ := h𝒮 S hS
         (hC p).mpr fun F hCF => hall F ⟨S, hS, fun q hq => (hC q).mp hq F hCF⟩⟩⟩

private theorem wallmanSpace_t1 {I : Type} (X : I → TopSpace) (U : Ultrafilter I) :
    IsT1 (wallmanSpace X U) := fun p =>
  ⟨fun F => p.mem F, fun q =>
    ⟨fun h => by subst h; exact fun _ hF => hF,
     fun hsub => maxFilter_ext fun F =>
       ⟨fun hqF => Classical.byContradiction fun hnpF =>
          let ⟨G, hpG, hbot⟩ := p.maximal F hnpF
          q.bot_not_mem (q.respects hbot (q.meet_mem hqF (hsub G hpG))),
        hsub F⟩⟩⟩

private theorem wallmanSpace_basicClosed {I : Type} (X : I → TopSpace) (U : Ultrafilter I)
    (F : ClosedFam X) : (wallmanSpace X U).IsClosed (fun p => p.mem F) :=
  ⟨fun G => G = F, fun p => ⟨fun h G hG => by subst hG; exact h, fun h => h F rfl⟩⟩

/-! ### Part 2: Indiscrete Counterexample to Recovery from `C_b` -/

private theorem contMap_indiscrete_const {Y : TopSpace} (hY : IsT1 Y)
    (f : ContMap indiscreteBool Y) (a b : Bool) : f.toFun a = f.toFun b :=
  match f.cont (fun y => y = f.toFun a) (hY (f.toFun a)) with
  | Or.inl hall => (hall b).symm
  | Or.inr hne => False.elim (hne a rfl)

private theorem contMap_ext {A B : TopSpace} {f g : ContMap A B}
    (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g; congr; funext x; exact h x

private def indiscreteEquivUnit (Y : TopSpace) (hY : IsT1 Y) :
    ContMap indiscreteBool Y ≃ ContMap unitSpace Y where
  toFun f := ⟨fun _ => f.toFun true, fun _ _ => trivial⟩
  invFun g := ⟨fun _ => g.toFun (), fun F _ => match Classical.em (F (g.toFun ())) with
    | Or.inl h => Or.inl fun _ => h | Or.inr h => Or.inr fun _ => h⟩
  left_inv f := contMap_ext fun b => contMap_indiscrete_const hY f true b
  right_inv g := contMap_ext fun u => by cases u; rfl

private theorem indiscrete_not_homeo_unit :
    ¬ ∃ (f : ContMap indiscreteBool unitSpace) (g : ContMap unitSpace indiscreteBool),
      ∀ b, g.toFun (f.toFun b) = b := by
  intro ⟨f, g, h⟩
  have ht := h true; have hf := h false
  have heq : f.toFun true = f.toFun false := by cases f.toFun true; cases f.toFun false; rfl
  rw [heq] at ht; rw [hf] at ht; exact Bool.noConfusion ht

private theorem wallman_indiscrete_subsingleton {I : Type} (U : Ultrafilter I)
    (p q : MaxFilter (fun _ : I => indiscreteBool) U) : p = q := by
  have hchar : ∀ (r : MaxFilter (fun _ : I => indiscreteBool) U) F,
      r.mem F ↔ latEq U F famTop := fun r F =>
    ⟨fun hrF => match U.ultra (fun i => ∀ b, (F i).1 b) with
       | Or.inl hall => U.upward hall fun i hi b => ⟨fun _ => trivial, fun _ => hi b⟩
       | Or.inr hno =>
         have hbot : latEq U F famBot := U.upward hno fun i hi b =>
           ⟨fun hFb => match (F i).2 with | Or.inl h => hi h | Or.inr h => h b hFb, False.elim⟩
         False.elim (r.bot_not_mem (r.respects hbot hrF)),
     fun htop => r.respects (U.upward htop fun i hi b => (hi b).symm) r.top_mem⟩
  exact maxFilter_ext fun F => (hchar p F).trans (hchar q F).symm

/-! ### Part 3: Topological Ultraproduct, Kolmogorov Quotient, and Non-Surjectivity -/

private theorem prodBasic_respects {I : Type} {X : I → TopSpace} (U : Ultrafilter I)
    (F : ClosedFam X) {x y : ∀ i, (X i).X} (hxy : prodEq U x y) :
    U.sets (fun i => (F i).1 (x i)) = U.sets (fun i => (F i).1 (y i)) :=
  propext ⟨fun hx => U.upward (U.inter_mem hx hxy) fun _ ⟨h1, h2⟩ => h2 ▸ h1,
           fun hy => U.upward (U.inter_mem hy hxy) fun _ ⟨h1, h2⟩ => h2.symm ▸ h1⟩

private def prodBasic {I : Type} {X : I → TopSpace} (U : Ultrafilter I) (F : ClosedFam X) :
    Quot (@prodEq I X U) → Prop :=
  Quot.lift (fun x => U.sets (fun i => (F i).1 (x i))) (fun _ _ h => prodBasic_respects U F h)

private theorem prodBasic_join {I : Type} {X : I → TopSpace} (U : Ultrafilter I)
    (F G : ClosedFam X) (q : Quot (@prodEq I X U)) :
    prodBasic U (famJoin F G) q ↔ prodBasic U F q ∨ prodBasic U G q := by
  induction q using Quot.ind with
  | _ x =>
    exact ⟨fun h => match U.ultra (fun i => (F i).1 (x i)) with
       | Or.inl hF => Or.inl hF
       | Or.inr hnF => Or.inr (U.upward (U.inter_mem h hnF) fun _ ⟨hfg, hnf⟩ => hfg.resolve_left hnf),
     fun h => h.elim (fun hF => U.upward hF fun _ => Or.inl) (fun hG => U.upward hG fun _ => Or.inr)⟩

private def prodSpace {I : Type} (X : I → TopSpace) (U : Ultrafilter I) : TopSpace where
  X := Quot (@prodEq I X U)
  IsClosed S := ∃ C : ClosedFam X → Prop, ∀ q, S q ↔ ∀ F, C F → prodBasic U F q
  closed_empty := ⟨fun F => F = famBot, fun q =>
    ⟨False.elim, by induction q using Quot.ind with | _ _ => exact fun h => U.empty_not_mem (h famBot rfl)⟩⟩
  closed_univ := ⟨fun _ => False, fun _ => ⟨fun _ _ h => False.elim h, fun _ => trivial⟩⟩
  closed_union := fun {S1 _S2} ⟨C1, hC1⟩ ⟨C2, hC2⟩ =>
    ⟨fun H => ∃ F G, C1 F ∧ C2 G ∧ H = famJoin F G, fun q =>
      ⟨fun h _ ⟨F, G, h1, h2, hH⟩ => hH ▸ (prodBasic_join U F G q).mpr
        (h.elim (fun hS1 => Or.inl ((hC1 q).mp hS1 F h1)) (fun hS2 => Or.inr ((hC2 q).mp hS2 G h2))),
       fun hall => match Classical.em (S1 q) with
         | Or.inl h1 => Or.inl h1
         | Or.inr hn1 =>
           have hex : ∃ F, C1 F ∧ ¬ prodBasic U F q := Classical.byContradiction fun hno =>
             hn1 ((hC1 q).mpr fun F hF => Classical.byContradiction fun hnp => hno ⟨F, hF, hnp⟩)
           let ⟨F, hCF, hnpF⟩ := hex
           Or.inr ((hC2 q).mpr fun G hCG =>
             ((prodBasic_join U F G q).mp (hall (famJoin F G) ⟨F, G, hCF, hCG, rfl⟩)).resolve_left hnpF)⟩⟩
  closed_inter := fun {_S1 _S2} ⟨C1, hC1⟩ ⟨C2, hC2⟩ =>
    ⟨fun F => C1 F ∨ C2 F, fun q =>
      ⟨fun ⟨h1, h2⟩ F h => h.elim ((hC1 q).mp h1 F) ((hC2 q).mp h2 F),
       fun h => ⟨(hC1 q).mpr fun F h1 => h F (Or.inl h1), (hC2 q).mpr fun F h2 => h F (Or.inr h2)⟩⟩⟩
  closed_sInter := fun 𝒮 h𝒮 =>
    ⟨fun F => ∃ S, 𝒮 S ∧ ∀ q, S q → prodBasic U F q, fun q =>
      ⟨fun hall _ ⟨S, hS, hSF⟩ => hSF q (hall S hS),
       fun hall S hS =>
         let ⟨_, hC⟩ := h𝒮 S hS
         (hC q).mpr fun F hCF => hall F ⟨S, hS, fun r hr => (hC r).mp hr F hCF⟩⟩⟩

private theorem prodSpace_t1 {I : Type} (X : I → TopSpace) (U : Ultrafilter I)
    (hT1 : ∀ i, IsT1 (X i)) : IsT1 (prodSpace X U) := by
  intro q
  change ∃ C : ClosedFam X → Prop, ∀ r, (r = q) ↔ ∀ F, C F → prodBasic U F r
  induction q using Quot.ind with
  | _ x =>
    let Fx : ClosedFam X := fun i => ⟨fun z => z = x i, hT1 i (x i)⟩
    refine ⟨fun F => F = Fx, fun r => ⟨fun hr => by subst hr; intro F hF; subst hF; exact U.upward U.univ_mem fun _ _ => rfl, ?_⟩⟩
    induction r using Quot.ind with
    | _ y => exact fun hy => Quot.sound (hy Fx rfl)

private def kolmEquivOfT1 (T : TopSpace) (hT1 : IsT1 T) : KolmQuot T ≃ T.X where
  toFun := Quot.lift id fun _ y hxy => (hxy _ (hT1 y)).mpr rfl
  invFun := Quot.mk (kolmRel T)
  left_inv q := by revert q; exact Quot.ind (fun _ => rfl)
  right_inv _ := rfl

private theorem contMap_factors_kolm {A B : TopSpace} (hB : IsT1 B) (f : ContMap A B) :
    ∃ h : KolmQuot A → B.X, ∀ x, h (Quot.mk _ x) = f.toFun x :=
  ⟨Quot.lift f.toFun fun _ y hxy =>
    (hxy (fun z => f.toFun z = f.toFun y) (f.cont _ (hB (f.toFun y)))).mpr rfl,
   fun _ => rfl⟩

private def ptMaxFilter {I : Type} {X : I → TopSpace} (U : Ultrafilter I) (hT1 : ∀ i, IsT1 (X i))
    (q : Quot (@prodEq I X U)) : MaxFilter X U where
  mem F := prodBasic U F q
  respects {F G} hFG hF := by
    induction q using Quot.ind with
    | _ x => exact U.upward (U.inter_mem hF hFG) fun i ⟨h1, h2⟩ => (h2 (x i)).mp h1
  top_mem := by induction q using Quot.ind with | _ _ => exact U.univ_mem
  bot_not_mem := by induction q using Quot.ind with | _ _ => exact U.empty_not_mem
  upward {F G} hF hFG := by
    induction q using Quot.ind with
    | _ x => exact U.upward (U.inter_mem hF hFG) fun i ⟨h1, h2⟩ => h2 (x i) h1
  meet_mem {F G} hF hG := by
    induction q using Quot.ind with
    | _ _ => exact U.inter_mem hF hG
  maximal F hnF := by
    induction q using Quot.ind with
    | _ x =>
      let Gx : ClosedFam X := fun i => ⟨fun z => z = x i, hT1 i (x i)⟩
      have hnS : U.sets (fun i => ¬ (F i).1 (x i)) := (U.ultra _).resolve_left hnF
      exact ⟨Gx, U.upward U.univ_mem fun _ _ => rfl,
       U.upward hnS fun i hi z => ⟨fun ⟨hFz, hzx⟩ => hi (hzx ▸ hFz), False.elim⟩⟩

private def wallmanEmbed {I : Type} (X : I → TopSpace) (U : Ultrafilter I)
    (hT1 : ∀ i, IsT1 (X i)) : ContMap (prodSpace X U) (wallmanSpace X U) where
  toFun := ptMaxFilter U hT1
  cont _ := fun ⟨C, hC⟩ => ⟨C, fun q => hC (ptMaxFilter U hT1 q)⟩

private theorem wallmanEmbed_inj {I : Type} (X : I → TopSpace) (U : Ultrafilter I)
    (hT1 : ∀ i, IsT1 (X i)) (a b : Quot (@prodEq I X U))
    (hab : (wallmanEmbed X U hT1).toFun a = (wallmanEmbed X U hT1).toFun b) : a = b := by
  induction a using Quot.ind with | _ x =>
  induction b using Quot.ind with | _ y =>
    let Fx : ClosedFam X := fun i => ⟨fun z => z = x i, hT1 i (x i)⟩
    have hmem : (ptMaxFilter U hT1 (Quot.mk (@prodEq I X U) y)).mem Fx := by
      dsimp [wallmanEmbed] at hab; rw [← hab]; exact U.upward U.univ_mem fun _ _ => rfl
    exact Quot.sound (U.upward hmem fun _ h => h.symm)

private def nonPrincipalWallman (q : Ultrafilter Nat) :
    MaxFilter (fun _ : Nat => discreteNat) (principalUF 0) where
  mem F := q.sets (F 0).1
  respects hFG hF := q.upward hF fun k hk => (hFG k).mp hk
  top_mem := q.univ_mem
  bot_not_mem := q.empty_not_mem
  upward hF hFG := q.upward hF fun k hk => hFG k hk
  meet_mem hF hG := q.inter_mem hF hG
  maximal F hnF :=
    let G : ClosedFam (fun _ : Nat => discreteNat) := fun _ => ⟨fun k => ¬ (F 0).1 k, trivial⟩
    ⟨G, (q.ultra _).resolve_left hnF, fun _ => ⟨fun ⟨h1, h2⟩ => h2 h1, False.elim⟩⟩

private theorem nonPrincipal_cofinite (q : Ultrafilter Nat) (hnp : ∀ n, ¬ q.sets (fun k => k = n)) :
    ∀ n, (nonPrincipalWallman q).mem (cofiniteFam n)
  | 0 => q.upward q.univ_mem fun _ _ => Nat.zero_le _
  | n + 1 =>
    have hne : q.sets (fun k => ¬ k = n) := (q.ultra _).resolve_left (hnp n)
    q.upward (q.inter_mem (nonPrincipal_cofinite q hnp n) hne) fun _ ⟨h1, h2⟩ => by
      dsimp [cofiniteFam] at h1; dsimp [cofiniteFam]; omega

private theorem nonPrincipal_outside_embed (q : Ultrafilter Nat)
    (hnp : ∀ n, ¬ q.sets (fun k => k = n)) :
    ∃ p : MaxFilter (fun _ : Nat => discreteNat) (principalUF 0),
      (∀ n, p.mem (cofiniteFam n)) ∧ (∀ x : Nat → Nat, ∃ F, p.mem F ∧ ¬ (F 0).1 (x 0)) :=
  ⟨nonPrincipalWallman q, nonPrincipal_cofinite q hnp,
   fun x => ⟨cofiniteFam (x 0 + 1), nonPrincipal_cofinite q hnp (x 0 + 1), by dsimp [cofiniteFam]; omega⟩⟩

end OMA.P_mo_136813

open OMA.S_mo_136813 OMA.P_mo_136813 in
theorem OMA.solution : type_of% @OMA.S_mo_136813.main :=
  ⟨fun X U => ⟨wallmanSpace X U, Equiv.refl _, wallmanSpace_t1 X U, wallmanSpace_basicClosed X U⟩,
   ⟨fun Y hY => ⟨indiscreteEquivUnit Y hY⟩, indiscrete_not_homeo_unit,
    fun U p q => wallman_indiscrete_subsingleton U p q⟩,
   fun X U hT1 => ⟨prodSpace X U, wallmanSpace X U, Equiv.refl _, Equiv.refl _,
     wallmanEmbed X U hT1, prodSpace_t1 X U hT1,
     ⟨kolmEquivOfT1 (prodSpace X U) (prodSpace_t1 X U hT1)⟩,
     wallmanEmbed_inj X U hT1, fun f => contMap_factors_kolm (wallmanSpace_t1 X U) f⟩,
   nonPrincipal_outside_embed⟩
