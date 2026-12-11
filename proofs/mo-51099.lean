import OMAStatements.S_mo_51099

namespace OMA.P_mo_51099

open OMA.S_mo_51099

/-! ## Basic Extensionality and Simplicial Helpers -/

private theorem monoMap_ext {m n : Nat} {f g : MonoMap m n}
    (h : ∀ i : Fin (m + 1), f.fn i = g.fn i) : f = g := by
  cases f with
  | mk fn1 mono1 =>
    cases g with
    | mk fn2 mono2 =>
      have hfn : fn1 = fn2 := funext h
      subst hfn
      rfl

private theorem simpHom_ext {X Y : SimpSet} {f g : SimpHom X Y}
    (h : ∀ (n : Nat) (x : X.obj n), f.app n x = g.app n x) : f = g := by
  cases f with
  | mk app1 nat1 =>
    cases g with
    | mk app2 nat2 =>
      have happ : app1 = app2 := funext fun n => funext fun x => h n x
      subst happ
      rfl

private theorem overHom_ext {S : SimpSet} {p q : Over S} {f g : OverHom p q}
    (h : f.hom = g.hom) : f = g := by
  cases f with
  | mk hom1 comm1 =>
    cases g with
    | mk hom2 comm2 =>
      subst h
      rfl

private theorem simpHom_comp_id {X Y : SimpSet} (f : SimpHom X Y) :
    SimpHom.comp f (SimpHom.id X) = f := by
  apply simpHom_ext
  intro n x
  rfl

private theorem simpHom_id_comp {X Y : SimpSet} (f : SimpHom X Y) :
    SimpHom.comp (SimpHom.id Y) f = f := by
  apply simpHom_ext
  intro n x
  rfl

private theorem simpHom_comp_assoc {W X Y Z : SimpSet}
    (h : SimpHom Y Z) (g : SimpHom X Y) (f : SimpHom W X) :
    SimpHom.comp (SimpHom.comp h g) f = SimpHom.comp h (SimpHom.comp g f) := by
  apply simpHom_ext
  intro n x
  rfl

private def overIso_refl {S : SimpSet} (p : Over S) : OverIso p p where
  toHom := { hom := SimpHom.id p.dom, comm := simpHom_comp_id p.proj }
  invHom := { hom := SimpHom.id p.dom, comm := simpHom_comp_id p.proj }
  left_inv := fun _ _ => rfl
  right_inv := fun _ _ => rfl

private def overIso_trans {S : SimpSet} {p q r : Over S}
    (e1 : OverIso p q) (e2 : OverIso q r) : OverIso p r where
  toHom := {
    hom := SimpHom.comp e2.toHom.hom e1.toHom.hom
    comm := by rw [← simpHom_comp_assoc, e2.toHom.comm, e1.toHom.comm]
  }
  invHom := {
    hom := SimpHom.comp e1.invHom.hom e2.invHom.hom
    comm := by rw [← simpHom_comp_assoc, e1.invHom.comm, e2.invHom.comm]
  }
  left_inv := fun n x => by
    dsimp only [SimpHom.comp]
    rw [e2.left_inv, e1.left_inv]
  right_inv := fun n z => by
    dsimp only [SimpHom.comp]
    rw [e1.right_inv, e2.right_inv]

private def constZero (n : Nat) : MonoMap n 1 where
  fn := fun _ => ⟨0, Nat.zero_lt_succ 1⟩
  mono := fun _ => Nat.le_refl 0

private def constOne (n : Nat) : MonoMap n 1 where
  fn := fun _ => ⟨1, Nat.succ_lt_succ Nat.zero_lt_one⟩
  mono := fun _ => Nat.le_refl 1

private def toTerminal (X : SimpSet) : SimpHom X (stdSimplex 0) where
  app := fun _ _ => { fn := fun _ => ⟨0, Nat.zero_lt_one⟩, mono := fun _ => Nat.le_refl 0 }
  nat := fun _ _ => rfl

private theorem stdSimplex0_subsingleton (n : Nat) (x y : (stdSimplex 0).obj n) : x = y := by
  apply monoMap_ext
  intro i
  apply Fin.ext
  have hx : (x.fn i).val = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (x.fn i).isLt)
  have hy : (y.fn i).val = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (y.fn i).isLt)
  rw [hx, hy]

private theorem stdSimplex0_unique_hom (X : SimpSet) (f g : SimpHom X (stdSimplex 0)) : f = g := by
  apply simpHom_ext
  intro n x
  exact stdSimplex0_subsingleton n (f.app n x) (g.app n x)

private def yonedaHom {X : SimpSet} {n : Nat} (x : X.obj n) : SimpHom (stdSimplex n) X where
  app := fun _ f => X.map f x
  nat := fun f g => X.map_comp g f x

private theorem yonedaHom_comp {X Y : SimpSet} {n : Nat} (h : SimpHom X Y) (x : X.obj n) :
    SimpHom.comp h (yonedaHom x) = yonedaHom (h.app n x) := by
  apply simpHom_ext
  intro m f
  exact h.nat f x

private theorem transport_rightFib {S : SimpSet} {p q : Over S}
    (e : OverIso p q) (hp : RightFib p) : RightFib q := by
  intro n k hk hkn u v hsq
  have hsq' : SimpHom.comp p.proj (SimpHom.comp e.invHom.hom u) = SimpHom.comp v (hornIncl n k) := by
    rw [← simpHom_comp_assoc, e.invHom.comm, hsq]
  rcases hp n k hk hkn (SimpHom.comp e.invHom.hom u) v hsq' with ⟨l, hl1, hl2⟩
  refine ⟨SimpHom.comp e.toHom.hom l, ?_, ?_⟩
  · apply simpHom_ext
    intro m x
    have h1 := congrArg (fun φ => φ.app m x) hl1
    dsimp only [SimpHom.comp] at h1 ⊢
    rw [h1, e.right_inv]
  · rw [← simpHom_comp_assoc, e.toHom.comm, hl2]

/-! ## Part 1: Naive Relativization Adjunction `naiveSdOver ⊣ naiveExOver` -/

private def part1_naive_adj (A : SimpAdjWithCounit) (S : SimpSet) (q p : Over S) :
    TypeIso (OverHom (naiveSdOver A S q) p) (OverHom q (naiveExOver A S p)) where
  toFun := fun α => {
    hom := {
      app := fun n x => ⟨(q.proj.app n x, ((A.adj q.dom p.dom).toFun α.hom).app n x), by
        have hcomm : SimpHom.comp p.proj α.hom = SimpHom.comp (A.eps S) (A.SdMap q.proj) := α.comm
        have hL : SimpHom.comp (A.eta S) q.proj =
            (A.adj q.dom S).toFun (SimpHom.comp (A.eps S) (A.SdMap q.proj)) :=
          (A.adj_nat_left q.proj (A.eps S)).symm
        have hR : (A.adj q.dom S).toFun (SimpHom.comp p.proj α.hom) =
            SimpHom.comp (A.ExMap p.proj) ((A.adj q.dom p.dom).toFun α.hom) :=
          A.adj_nat_right p.proj α.hom
        have hEq : SimpHom.comp (A.eta S) q.proj =
            SimpHom.comp (A.ExMap p.proj) ((A.adj q.dom p.dom).toFun α.hom) :=
          hL.trans ((congrArg (A.adj q.dom S).toFun hcomm.symm).trans hR)
        exact congrArg (fun φ => φ.app n x) hEq⟩
      nat := fun f x => by
        dsimp only [naiveExOver]
        apply Subtype.ext
        dsimp only
        congr 1
        · exact q.proj.nat f x
        · exact ((A.adj q.dom p.dom).toFun α.hom).nat f x
    }
    comm := by
      apply simpHom_ext
      intro n x
      rfl
  }
  invFun := fun β =>
    let sndβ : SimpHom q.dom (A.ExObj p.dom) := {
      app := fun n x => (β.hom.app n x).1.2
      nat := fun f x => congrArg (fun z => z.1.2) (β.hom.nat f x)
    }
    {
      hom := (A.adj q.dom p.dom).invFun sndβ
      comm := by
        have hEqAdj : (A.adj q.dom S).toFun (SimpHom.comp p.proj ((A.adj q.dom p.dom).invFun sndβ)) =
            (A.adj q.dom S).toFun (SimpHom.comp (A.eps S) (A.SdMap q.proj)) := by
          rw [A.adj_nat_right, (A.adj q.dom p.dom).right_inv, A.adj_nat_left]
          apply simpHom_ext
          intro n x
          dsimp only [SimpHom.comp, sndβ]
          have h1 : (β.hom.app n x).1.1 = q.proj.app n x :=
            congrArg (fun φ => φ.app n x) β.comm
          rw [← (β.hom.app n x).2, h1]
          rfl
        have h := congrArg (A.adj q.dom S).invFun hEqAdj
        rw [(A.adj q.dom S).left_inv, (A.adj q.dom S).left_inv] at h
        exact h
    }
  left_inv := fun α => by
    apply overHom_ext
    dsimp only
    have hsnd : ({
        app := fun n x => ((A.adj q.dom p.dom).toFun α.hom).app n x
        nat := _
      } : SimpHom q.dom (A.ExObj p.dom)) = (A.adj q.dom p.dom).toFun α.hom :=
      simpHom_ext fun _ _ => rfl
    change (A.adj q.dom p.dom).invFun _ = α.hom
    rw [hsnd]
    exact (A.adj q.dom p.dom).left_inv α.hom
  right_inv := fun β => by
    apply overHom_ext
    apply simpHom_ext
    intro n x
    dsimp only
    apply Subtype.ext
    dsimp only
    have h1 : q.proj.app n x = (β.hom.app n x).1.1 :=
      (congrArg (fun φ => φ.app n x) β.comm).symm
    have h2 : ((A.adj q.dom p.dom).toFun ((A.adj q.dom p.dom).invFun {
        app := fun m y => (β.hom.app m y).1.2
        nat := fun f y => congrArg (fun z => z.1.2) (β.hom.nat f y)
      })).app n x = (β.hom.app n x).1.2 := by
      rw [(A.adj q.dom p.dom).right_inv]
    cases hpair : (β.hom.app n x).1 with
    | mk fst snd =>
      rw [hpair] at h1 h2
      dsimp only at h1 h2
      rw [h1, h2]

/-! ## Part 3: Strict Asymmetry of Right vs. Left Fibrations over `Δ^1` -/

private theorem rightFib_i0Over : RightFib i0Over := by
  intro n k hk hkn u v hsq
  refine ⟨toTerminal (stdSimplex n), ?_, ?_⟩
  · exact stdSimplex0_unique_hom (horn n k) _ _
  · have hn_pos : 0 < n := Nat.lt_of_lt_of_le hk hkn
    let ptN : MonoMap 0 n := {
      fn := fun _ => ⟨n, Nat.lt_succ_self n⟩
      mono := fun _ => Nat.le_refl n
    }
    have hptN_horn : ∃ j : Fin (n + 1), j.val ≠ k ∧ ∀ i : Fin 1, ptN.fn i ≠ j := by
      refine ⟨⟨0, Nat.zero_lt_succ n⟩, Nat.ne_of_lt hk, fun _ h => ?_⟩
      have h0 : n = 0 := congrArg Fin.val h
      omega
    have hvalN : (v.app n (MonoMap.id n)).fn ⟨n, Nat.lt_succ_self n⟩ = ⟨0, Nat.zero_lt_succ 1⟩ := by
      have hv0 := congrArg (fun φ => (φ.app 0 ⟨ptN, hptN_horn⟩).fn ⟨0, Nat.zero_lt_one⟩) hsq
      dsimp only [SimpHom.comp, i0Over, hornIncl] at hv0
      have hnat := v.nat ptN (MonoMap.id n)
      have hcomp : (stdSimplex n).map ptN (MonoMap.id n) = ptN := by
        apply monoMap_ext
        intro _
        rfl
      rw [hcomp] at hnat
      have hv1 := congrArg (fun f => f.fn ⟨0, Nat.zero_lt_one⟩) hnat
      dsimp only [stdSimplex, MonoMap.comp, ptN] at hv1
      rw [← hv1, ← hv0]
    apply simpHom_ext
    intro m f
    apply monoMap_ext
    intro t
    have hnat := v.nat f (MonoMap.id n)
    have hcomp : (stdSimplex n).map f (MonoMap.id n) = f := by
      apply monoMap_ext
      intro _
      rfl
    rw [hcomp] at hnat
    have hft := congrArg (fun g => g.fn t) hnat
    dsimp only [stdSimplex, MonoMap.comp] at hft
    rw [hft]
    have hle : ((v.app n (MonoMap.id n)).fn (f.fn t)).val ≤
        ((v.app n (MonoMap.id n)).fn ⟨n, Nat.lt_succ_self n⟩).val :=
      (v.app n (MonoMap.id n)).mono (Nat.le_of_lt_succ (f.fn t).isLt)
    rw [hvalN] at hle
    apply Fin.ext
    exact (Nat.eq_zero_of_le_zero hle).symm

private theorem not_leftFib_i0Over : ¬ LeftFib i0Over := by
  intro hL
  have hllp := hL 1 0 Nat.zero_lt_one (toTerminal (horn 1 0)) (SimpHom.id (stdSimplex 1)) (by
    apply simpHom_ext
    intro m x
    apply monoMap_ext
    intro t
    dsimp only [SimpHom.comp, i0Over, toTerminal, SimpHom.id, hornIncl]
    rcases x.2 with ⟨j, hj0, hxj⟩
    have hjlt := j.isLt
    have hj1 : j = ⟨1, Nat.succ_lt_succ Nat.zero_lt_one⟩ := by
      apply Fin.ext
      dsimp only
      omega
    have hne := hxj t
    rw [hj1] at hne
    apply Fin.ext
    dsimp only
    have hlt := (x.1.fn t).isLt
    have hval : (x.1.fn t).val ≠ 1 := fun h => hne (Fin.ext h)
    omega)
  rcases hllp with ⟨l, _, hl2⟩
  have h1 := congrArg (fun φ => (φ.app 1 (MonoMap.id 1)).fn ⟨1, Nat.succ_lt_succ Nat.zero_lt_one⟩) hl2
  dsimp only [SimpHom.comp, i0Over, SimpHom.id, MonoMap.id] at h1
  have h01 : (0 : Nat) = 1 := congrArg Fin.val h1
  cases h01

private theorem leftFib_i1Over : LeftFib i1Over := by
  intro n k hkn u v hsq
  refine ⟨toTerminal (stdSimplex n), ?_, ?_⟩
  · exact stdSimplex0_unique_hom (horn n k) _ _
  · have hn_pos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le k) hkn
    let pt0n : MonoMap 0 n := {
      fn := fun _ => ⟨0, Nat.zero_lt_succ n⟩
      mono := fun _ => Nat.le_refl 0
    }
    have hpt0_horn : ∃ j : Fin (n + 1), j.val ≠ k ∧ ∀ i : Fin 1, pt0n.fn i ≠ j := by
      refine ⟨⟨n, Nat.lt_succ_self n⟩, Nat.ne_of_gt hkn, fun _ h => ?_⟩
      have h0 : 0 = n := congrArg Fin.val h
      omega
    have hval0 : (v.app n (MonoMap.id n)).fn ⟨0, Nat.zero_lt_succ n⟩ =
        ⟨1, Nat.succ_lt_succ Nat.zero_lt_one⟩ := by
      have hv0 := congrArg (fun φ => (φ.app 0 ⟨pt0n, hpt0_horn⟩).fn ⟨0, Nat.zero_lt_one⟩) hsq
      dsimp only [SimpHom.comp, i1Over, hornIncl] at hv0
      have hnat := v.nat pt0n (MonoMap.id n)
      have hcomp : (stdSimplex n).map pt0n (MonoMap.id n) = pt0n := by
        apply monoMap_ext
        intro _
        rfl
      rw [hcomp] at hnat
      have hv1 := congrArg (fun f => f.fn ⟨0, Nat.zero_lt_one⟩) hnat
      dsimp only [stdSimplex, MonoMap.comp, pt0n] at hv1
      rw [← hv1, ← hv0]
    apply simpHom_ext
    intro m f
    apply monoMap_ext
    intro t
    have hnat := v.nat f (MonoMap.id n)
    have hcomp : (stdSimplex n).map f (MonoMap.id n) = f := by
      apply monoMap_ext
      intro _
      rfl
    rw [hcomp] at hnat
    have hft := congrArg (fun g => g.fn t) hnat
    dsimp only [stdSimplex, MonoMap.comp] at hft
    rw [hft]
    have hge : ((v.app n (MonoMap.id n)).fn ⟨0, Nat.zero_lt_succ n⟩).val ≤
        ((v.app n (MonoMap.id n)).fn (f.fn t)).val :=
      (v.app n (MonoMap.id n)).mono (Nat.zero_le _)
    rw [hval0] at hge
    dsimp only at hge
    have hlt := ((v.app n (MonoMap.id n)).fn (f.fn t)).isLt
    apply Fin.ext
    dsimp only [SimpHom.comp, i1Over]
    omega

private theorem not_rightFib_i1Over : ¬ RightFib i1Over := by
  intro hR
  have hllp := hR 1 1 Nat.zero_lt_one (Nat.le_refl 1) (toTerminal (horn 1 1)) (SimpHom.id (stdSimplex 1)) (by
    apply simpHom_ext
    intro m x
    apply monoMap_ext
    intro t
    dsimp only [SimpHom.comp, i1Over, toTerminal, SimpHom.id, hornIncl]
    rcases x.2 with ⟨j, hj1, hxj⟩
    have hjlt := j.isLt
    have hj0 : j = ⟨0, Nat.zero_lt_succ 1⟩ := by
      apply Fin.ext
      dsimp only
      omega
    have hne := hxj t
    rw [hj0] at hne
    apply Fin.ext
    dsimp only
    have hlt := (x.1.fn t).isLt
    have hval : (x.1.fn t).val ≠ 0 := fun h => hne (Fin.ext h)
    omega)
  rcases hllp with ⟨l, _, hl2⟩
  have h0 := congrArg (fun φ => (φ.app 1 (MonoMap.id 1)).fn ⟨0, Nat.zero_lt_succ 1⟩) hl2
  dsimp only [SimpHom.comp, i1Over, SimpHom.id, MonoMap.id] at h0
  have h10 : (1 : Nat) = 0 := congrArg Fin.val h0
  cases h10

/-! ## Part 2: Failure of Naive `Ex_{Δ^1}` (Concrete Kan `Ex` and General Vertex-Surjective `Sd ⊣ Ex`) -/

private theorem maxOfMask_singleton :
    ∀ {n : Nat} (t : Fin (n + 1)) (hne : ∃ i : Fin (n + 1), decide (i = t) = true),
      maxOfMask (fun i => decide (i = t)) hne = t
  | 0, t, _ => by
    apply Fin.ext
    exact (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ t.isLt)).symm
  | k + 1, t, hne => by
    unfold maxOfMask
    split
    · rename_i hm
      exact of_decide_eq_true hm
    · rename_i hm
      dsimp only at hm
      have hne_top : t.val ≠ k + 1 := by
        intro heq
        have hteq : (⟨k + 1, Nat.lt_succ_self (k + 1)⟩ : Fin (k + 2)) = t := Fin.ext heq.symm
        rw [hteq] at hm
        simp at hm
      have hlt : t.val < k + 1 := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ t.isLt) hne_top
      let t' : Fin (k + 1) := ⟨t.val, hlt⟩
      have hfun : (fun i : Fin (k + 1) => decide ((⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (k + 2)) = t)) =
          (fun i : Fin (k + 1) => decide (i = t')) := by
        funext i
        cases hd : decide (i = t') with
        | true =>
          have hi : i = t' := of_decide_eq_true hd
          have hval : i.val = t.val := congrArg Fin.val hi
          have hi' : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (k + 2)) = t := Fin.ext hval
          rw [hi']
          simp
        | false =>
          cases hd2 : decide ((⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (k + 2)) = t) with
          | false => rfl
          | true =>
            have hi' : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (k + 2)) = t := of_decide_eq_true hd2
            have hval : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (k + 2)).val = t.val := congrArg Fin.val hi'
            have hi : i = t' := Fin.ext hval
            rw [hi] at hd
            simp at hd
      have hih := maxOfMask_singleton t' ⟨t', by simp⟩
      have hprev : maxOfMask (fun i : Fin (k + 1) => decide ((⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (k + 2)) = t))
          (by
            rcases hne with ⟨i, hi⟩
            cases hlti : Nat.lt_or_eq_of_le (Nat.le_of_lt_succ i.isLt) with
            | inl h' => exact ⟨⟨i.val, h'⟩, hi⟩
            | inr h' =>
              have heq : i = ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ := Fin.ext h'
              rw [heq] at hi
              rw [hm] at hi
              cases hi) = t' := by
        have hstep : ∀ (f g : Fin (k + 1) → Bool) (hf : ∃ i, f i = true) (hg : ∃ i, g i = true),
            f = g → maxOfMask f hf = maxOfMask g hg := by
          intro f g hf hg hfg
          subst hfg
          rfl
        exact (hstep _ _ _ _ hfun).trans hih
      apply Fin.ext
      dsimp only
      exact congrArg Fin.val hprev

private def kanExOver_i1_iso : OverIso (kanExOver (stdSimplex 1) i1Over) i1Over where
  toHom := {
    hom := toTerminal (kanExOver (stdSimplex 1) i1Over).dom
    comm := by
      apply simpHom_ext
      intro n x
      apply monoMap_ext
      intro t
      dsimp only [SimpHom.comp, i1Over, toTerminal, kanExOver]
      let sing : (sdSimplex n).obj 0 := ⟨fun _ => {
          mask := fun i => decide (i = t)
          nonempty := ⟨t, by simp⟩
        }, fun _ _ h => h⟩
      have hev := congrArg (fun φ => (φ.app 0 sing).fn ⟨0, Nat.zero_lt_one⟩) x.2
      dsimp only [kanEta, kanExMap, SimpHom.comp, stdSimplex, MonoMap.comp, kanLastVertex, i1Over] at hev
      have hmax : maxOfMask (fun i => decide (i = t)) ⟨t, by simp⟩ = t :=
        maxOfMask_singleton t ⟨t, by simp⟩
      rw [hmax] at hev
      exact hev.symm
  }
  invHom := {
    hom := {
      app := fun n _ => ⟨(constOne n, toTerminal (sdSimplex n)), by
        apply simpHom_ext
        intro m c
        apply monoMap_ext
        intro t
        rfl⟩
      nat := fun _ _ => by
        apply Subtype.ext
        dsimp only [kanExOver, kanEx, SimpHom.comp]
        rfl
    }
    comm := by
      apply simpHom_ext
      intro n x
      apply monoMap_ext
      intro t
      rfl
  }
  left_inv := fun n x => by
    apply Subtype.ext
    dsimp only [toTerminal]
    cases x with
    | mk pair hp =>
      cases pair with
      | mk s α =>
        dsimp only at hp ⊢
        congr 1
        · apply monoMap_ext
          intro t
          let sing : (sdSimplex n).obj 0 := ⟨fun _ => {
              mask := fun i => decide (i = t)
              nonempty := ⟨t, by simp⟩
            }, fun _ _ h => h⟩
          have hev := congrArg (fun φ => (φ.app 0 sing).fn ⟨0, Nat.zero_lt_one⟩) hp
          dsimp only [kanEta, kanExMap, SimpHom.comp, stdSimplex, MonoMap.comp, kanLastVertex, i1Over] at hev
          have hmax : maxOfMask (fun i => decide (i = t)) ⟨t, by simp⟩ = t :=
            maxOfMask_singleton t ⟨t, by simp⟩
          rw [hmax] at hev
          exact hev.symm
        · exact stdSimplex0_unique_hom (sdSimplex n) _ _
  right_inv := fun n y => stdSimplex0_subsingleton n _ y

private def kanExOver_map_iso {S : SimpSet} {p q : Over S} (e : OverIso p q) :
    OverIso (kanExOver S p) (kanExOver S q) where
  toHom := {
    hom := {
      app := fun n x => ⟨(x.1.1, SimpHom.comp e.toHom.hom x.1.2), by
        dsimp only [kanExMap]
        have h1 : SimpHom.comp q.proj (SimpHom.comp e.toHom.hom x.1.2) =
            SimpHom.comp p.proj x.1.2 := by
          apply simpHom_ext
          intro m c
          have hc := congrArg (fun φ => φ.app m (x.1.2.app m c)) e.toHom.comm
          exact hc
        exact x.2.trans h1.symm⟩
      nat := fun f x => by
        apply Subtype.ext
        dsimp only [kanExOver, kanEx]
        congr 1
    }
    comm := by
      apply simpHom_ext
      intro n x
      rfl
  }
  invHom := {
    hom := {
      app := fun n y => ⟨(y.1.1, SimpHom.comp e.invHom.hom y.1.2), by
        dsimp only [kanExMap]
        have h1 : SimpHom.comp p.proj (SimpHom.comp e.invHom.hom y.1.2) =
            SimpHom.comp q.proj y.1.2 := by
          apply simpHom_ext
          intro m c
          have hc := congrArg (fun φ => φ.app m (y.1.2.app m c)) e.invHom.comm
          exact hc
        exact y.2.trans h1.symm⟩
      nat := fun f y => by
        apply Subtype.ext
        dsimp only [kanExOver, kanEx]
        congr 1
    }
    comm := by
      apply simpHom_ext
      intro n y
      rfl
  }
  left_inv := fun n x => by
    apply Subtype.ext
    dsimp only
    congr 1
    apply simpHom_ext
    intro m c
    exact e.left_inv m (x.1.2.app m c)
  right_inv := fun n y => by
    apply Subtype.ext
    dsimp only
    congr 1
    apply simpHom_ext
    intro m c
    exact e.right_inv m (y.1.2.app m c)

private def iterKanExOver_i1_iso : ∀ k : Nat, OverIso (iterKanExOver (stdSimplex 1) k i1Over) i1Over
  | 0 => overIso_refl i1Over
  | k + 1 => overIso_trans (kanExOver_map_iso (iterKanExOver_i1_iso k)) kanExOver_i1_iso

private theorem exMap_id (A : SimpAdjWithCounit) (X : SimpSet) :
    A.ExMap (SimpHom.id X) = SimpHom.id (A.ExObj X) := by
  let h := (A.adj (A.ExObj X) X).invFun (SimpHom.id (A.ExObj X))
  have h1 : SimpHom.comp (A.ExMap (SimpHom.id X)) (SimpHom.id (A.ExObj X)) =
      SimpHom.id (A.ExObj X) := by
    calc SimpHom.comp (A.ExMap (SimpHom.id X)) (SimpHom.id (A.ExObj X))
        = SimpHom.comp (A.ExMap (SimpHom.id X)) ((A.adj (A.ExObj X) X).toFun h) := by
            rw [(A.adj (A.ExObj X) X).right_inv]
      _ = (A.adj (A.ExObj X) X).toFun (SimpHom.comp (SimpHom.id X) h) := by
            exact (A.adj_nat_right (SimpHom.id X) h).symm
      _ = (A.adj (A.ExObj X) X).toFun h := by rw [simpHom_id_comp]
      _ = SimpHom.id (A.ExObj X) := (A.adj (A.ExObj X) X).right_inv _
  rw [simpHom_comp_id] at h1
  exact h1

private theorem exMap_comp (A : SimpAdjWithCounit) {X Y Z : SimpSet}
    (g : SimpHom Y Z) (f : SimpHom X Y) :
    A.ExMap (SimpHom.comp g f) = SimpHom.comp (A.ExMap g) (A.ExMap f) := by
  let h := (A.adj (A.ExObj X) X).invFun (SimpHom.id (A.ExObj X))
  have h1 : SimpHom.comp (A.ExMap (SimpHom.comp g f)) (SimpHom.id (A.ExObj X)) =
      SimpHom.comp (SimpHom.comp (A.ExMap g) (A.ExMap f)) (SimpHom.id (A.ExObj X)) := by
    calc SimpHom.comp (A.ExMap (SimpHom.comp g f)) (SimpHom.id (A.ExObj X))
        = SimpHom.comp (A.ExMap (SimpHom.comp g f)) ((A.adj (A.ExObj X) X).toFun h) := by
            rw [(A.adj (A.ExObj X) X).right_inv]
      _ = (A.adj (A.ExObj X) Z).toFun (SimpHom.comp (SimpHom.comp g f) h) := by
            exact (A.adj_nat_right (SimpHom.comp g f) h).symm
      _ = (A.adj (A.ExObj X) Z).toFun (SimpHom.comp g (SimpHom.comp f h)) := by
            rw [simpHom_comp_assoc]
      _ = SimpHom.comp (A.ExMap g) ((A.adj (A.ExObj X) Y).toFun (SimpHom.comp f h)) := by
            exact A.adj_nat_right g (SimpHom.comp f h)
      _ = SimpHom.comp (A.ExMap g) (SimpHom.comp (A.ExMap f) ((A.adj (A.ExObj X) X).toFun h)) := by
            rw [A.adj_nat_right f h]
      _ = SimpHom.comp (SimpHom.comp (A.ExMap g) (A.ExMap f)) ((A.adj (A.ExObj X) X).toFun h) := by
            rw [simpHom_comp_assoc]
      _ = SimpHom.comp (SimpHom.comp (A.ExMap g) (A.ExMap f)) (SimpHom.id (A.ExObj X)) := by
            rw [(A.adj (A.ExObj X) X).right_inv]
  rw [simpHom_comp_id, simpHom_comp_id] at h1
  exact h1

private theorem exObj_terminal_subsingleton (A : SimpAdjWithCounit) (n : Nat)
    (a b : (A.ExObj (stdSimplex 0)).obj n) : a = b := by
  have hy : yonedaHom a = yonedaHom b := by
    have hinv : (A.adj (stdSimplex n) (stdSimplex 0)).invFun (yonedaHom a) =
        (A.adj (stdSimplex n) (stdSimplex 0)).invFun (yonedaHom b) :=
      stdSimplex0_unique_hom _ _ _
    have hto := congrArg (A.adj (stdSimplex n) (stdSimplex 0)).toFun hinv
    rw [(A.adj (stdSimplex n) (stdSimplex 0)).right_inv,
        (A.adj (stdSimplex n) (stdSimplex 0)).right_inv] at hto
    exact hto
  have hid := congrArg (fun φ => φ.app n (MonoMap.id n)) hy
  dsimp only [yonedaHom] at hid
  rw [(A.ExObj (stdSimplex 0)).map_id, (A.ExObj (stdSimplex 0)).map_id] at hid
  exact hid

private def exObj_terminal_pt (A : SimpAdjWithCounit) (n : Nat) :
    (A.ExObj (stdSimplex 0)).obj n :=
  ((A.adj (stdSimplex n) (stdSimplex 0)).toFun (toTerminal (A.SdObj (stdSimplex n)))).app n (MonoMap.id n)

private theorem naiveExOver_i1_fst_eq_one (A : SimpAdjWithCounit)
    (w0 : (A.SdObj (stdSimplex 0)).obj 0) (n : Nat)
    (s : (stdSimplex 1).obj n) (β : (A.ExObj i1Over.dom).obj n)
    (hp : (A.eta (stdSimplex 1)).app n s = (A.ExMap i1Over.proj).app n β) :
    s = constOne n := by
  apply monoMap_ext
  intro t
  let ptT : MonoMap 0 n := { fn := fun _ => t, mono := fun _ => Nat.le_refl t.val }
  let s0 : (stdSimplex 1).obj 0 := (stdSimplex 1).map ptT s
  let β0 : (A.ExObj i1Over.dom).obj 0 := (A.ExObj i1Over.dom).map ptT β
  have hp0 : (A.eta (stdSimplex 1)).app 0 s0 = (A.ExMap i1Over.proj).app 0 β0 := by
    dsimp only [s0, β0]
    rw [(A.eta (stdSimplex 1)).nat, (A.ExMap i1Over.proj).nat, hp]
  have hy_eq : SimpHom.comp (A.eta (stdSimplex 1)) (yonedaHom s0) =
      SimpHom.comp (A.ExMap i1Over.proj) (yonedaHom β0) := by
    rw [yonedaHom_comp, yonedaHom_comp, hp0]
  have hL : SimpHom.comp (A.eta (stdSimplex 1)) (yonedaHom s0) =
      (A.adj (stdSimplex 0) (stdSimplex 1)).toFun
        (SimpHom.comp (yonedaHom s0) (A.eps (stdSimplex 0))) := by
    rw [← A.eps_nat (yonedaHom s0), A.adj_nat_left]
    rfl
  let g0 : SimpHom (A.SdObj (stdSimplex 0)) i1Over.dom :=
    (A.adj (stdSimplex 0) i1Over.dom).invFun (yonedaHom β0)
  have hR : SimpHom.comp (A.ExMap i1Over.proj) (yonedaHom β0) =
      (A.adj (stdSimplex 0) (stdSimplex 1)).toFun (SimpHom.comp i1Over.proj g0) := by
    have h1 : (A.adj (stdSimplex 0) (stdSimplex 1)).toFun (SimpHom.comp i1Over.proj g0) =
        SimpHom.comp (A.ExMap i1Over.proj) ((A.adj (stdSimplex 0) i1Over.dom).toFun g0) :=
      A.adj_nat_right i1Over.proj g0
    rw [h1, (A.adj (stdSimplex 0) i1Over.dom).right_inv]
  have hEqAdj : (A.adj (stdSimplex 0) (stdSimplex 1)).toFun
        (SimpHom.comp (yonedaHom s0) (A.eps (stdSimplex 0))) =
      (A.adj (stdSimplex 0) (stdSimplex 1)).toFun (SimpHom.comp i1Over.proj g0) :=
    hL.symm.trans (hy_eq.trans hR)
  have htrans := congrArg (A.adj (stdSimplex 0) (stdSimplex 1)).invFun hEqAdj
  rw [(A.adj (stdSimplex 0) (stdSimplex 1)).left_inv,
      (A.adj (stdSimplex 0) (stdSimplex 1)).left_inv] at htrans
  have hev := congrArg (fun φ => (φ.app 0 w0).fn ⟨0, Nat.zero_lt_one⟩) htrans
  dsimp only [SimpHom.comp, yonedaHom, stdSimplex, MonoMap.comp, i1Over, s0, ptT] at hev
  exact hev

private def naiveExOver_i1_iso (A : SimpAdjWithCounit)
    (w0 : (A.SdObj (stdSimplex 0)).obj 0) :
    OverIso (naiveExOver A (stdSimplex 1) i1Over) i1Over where
  toHom := {
    hom := toTerminal (naiveExOver A (stdSimplex 1) i1Over).dom
    comm := by
      apply simpHom_ext
      intro n x
      dsimp only [SimpHom.comp, i1Over, toTerminal, naiveExOver]
      exact (naiveExOver_i1_fst_eq_one A w0 n x.1.1 x.1.2 x.2).symm
  }
  invHom := {
    hom := {
      app := fun n _ => ⟨(constOne n, exObj_terminal_pt A n), by
        let c1 : (stdSimplex 1).obj n := constOne n
        let p0 : (A.ExObj i1Over.dom).obj n := exObj_terminal_pt A n
        let to0 : SimpHom (stdSimplex n) i1Over.dom := toTerminal (stdSimplex n)
        let to0Sd : SimpHom (A.SdObj (stdSimplex n)) i1Over.dom := toTerminal (A.SdObj (stdSimplex n))
        have h1 : yonedaHom c1 = SimpHom.comp i1Over.proj to0 := by
          apply simpHom_ext
          intro m f
          apply monoMap_ext
          intro t
          rfl
        have hL : SimpHom.comp (A.eta (stdSimplex 1)) (yonedaHom c1) =
            (A.adj (stdSimplex n) (stdSimplex 1)).toFun (SimpHom.comp i1Over.proj to0Sd) := by
          rw [h1]
          have ha : (A.adj (stdSimplex n) (stdSimplex 1)).toFun
              (SimpHom.comp (A.eps (stdSimplex 1)) (A.SdMap (SimpHom.comp i1Over.proj to0))) =
              SimpHom.comp (A.eta (stdSimplex 1)) (SimpHom.comp i1Over.proj to0) :=
            A.adj_nat_left (SimpHom.comp i1Over.proj to0) (A.eps (stdSimplex 1))
          rw [← ha, A.eps_nat, simpHom_comp_assoc]
          have hu : SimpHom.comp to0 (A.eps (stdSimplex n)) = to0Sd :=
            stdSimplex0_unique_hom (A.SdObj (stdSimplex n)) _ _
          rw [hu]
        have hR : SimpHom.comp (A.ExMap i1Over.proj) (yonedaHom p0) =
            (A.adj (stdSimplex n) (stdSimplex 1)).toFun (SimpHom.comp i1Over.proj to0Sd) := by
          have ha : (A.adj (stdSimplex n) (stdSimplex 1)).toFun (SimpHom.comp i1Over.proj to0Sd) =
              SimpHom.comp (A.ExMap i1Over.proj) ((A.adj (stdSimplex n) i1Over.dom).toFun to0Sd) :=
            A.adj_nat_right i1Over.proj to0Sd
          rw [ha]
          have hu : (yonedaHom p0 : SimpHom (stdSimplex n) (A.ExObj i1Over.dom)) =
              (A.adj (stdSimplex n) i1Over.dom).toFun to0Sd := by
            apply simpHom_ext
            intro m f
            exact exObj_terminal_subsingleton A m _ _
          rw [hu]
        have h2 : SimpHom.comp (A.eta (stdSimplex 1)) (yonedaHom c1) =
            SimpHom.comp (A.ExMap i1Over.proj) (yonedaHom p0) := hL.trans hR.symm
        have hid := congrArg (fun φ => φ.app n (MonoMap.id n)) h2
        dsimp only [SimpHom.comp, yonedaHom] at hid
        rw [(stdSimplex 1).map_id, (A.ExObj i1Over.dom).map_id] at hid
        exact hid⟩
      nat := fun f _ => by
        apply Subtype.ext
        dsimp only [naiveExOver]
        congr 1
        exact exObj_terminal_subsingleton A _ _ _
    }
    comm := by
      apply simpHom_ext
      intro n x
      apply monoMap_ext
      intro t
      rfl
  }
  left_inv := fun n x => by
    apply Subtype.ext
    dsimp only [toTerminal]
    cases x with
    | mk pair hp =>
      cases pair with
      | mk s β =>
        dsimp only at hp ⊢
        congr 1
        · exact (naiveExOver_i1_fst_eq_one A w0 n s β hp).symm
        · exact exObj_terminal_subsingleton A n _ _
  right_inv := fun n y => stdSimplex0_subsingleton n _ y

private def naiveExOver_map_iso (A : SimpAdjWithCounit) {S : SimpSet} {p q : Over S}
    (e : OverIso p q) : OverIso (naiveExOver A S p) (naiveExOver A S q) where
  toHom := {
    hom := {
      app := fun n x => ⟨(x.1.1, (A.ExMap e.toHom.hom).app n x.1.2), by
        have h1 : (A.ExMap q.proj).app n ((A.ExMap e.toHom.hom).app n x.1.2) =
            (A.ExMap p.proj).app n x.1.2 := by
          have hc := congrArg (fun φ => φ.app n x.1.2) (exMap_comp A q.proj e.toHom.hom)
          have hcomm := congrArg (fun ψ => (A.ExMap ψ).app n x.1.2) e.toHom.comm
          exact hc.symm.trans hcomm
        exact x.2.trans h1.symm⟩
      nat := fun f x => by
        apply Subtype.ext
        dsimp only [naiveExOver]
        congr 1
        exact (A.ExMap e.toHom.hom).nat f x.1.2
    }
    comm := by
      apply simpHom_ext
      intro n x
      rfl
  }
  invHom := {
    hom := {
      app := fun n y => ⟨(y.1.1, (A.ExMap e.invHom.hom).app n y.1.2), by
        have h1 : (A.ExMap p.proj).app n ((A.ExMap e.invHom.hom).app n y.1.2) =
            (A.ExMap q.proj).app n y.1.2 := by
          have hc := congrArg (fun φ => φ.app n y.1.2) (exMap_comp A p.proj e.invHom.hom)
          have hcomm := congrArg (fun ψ => (A.ExMap ψ).app n y.1.2) e.invHom.comm
          exact hc.symm.trans hcomm
        exact y.2.trans h1.symm⟩
      nat := fun f y => by
        apply Subtype.ext
        dsimp only [naiveExOver]
        congr 1
        exact (A.ExMap e.invHom.hom).nat f y.1.2
    }
    comm := by
      apply simpHom_ext
      intro n y
      rfl
  }
  left_inv := fun n x => by
    apply Subtype.ext
    dsimp only
    congr 1
    have hc := congrArg (fun φ => φ.app n x.1.2) (exMap_comp A e.invHom.hom e.toHom.hom)
    have hid : SimpHom.comp e.invHom.hom e.toHom.hom = SimpHom.id p.dom := by
      apply simpHom_ext
      intro m z
      exact e.left_inv m z
    have h2 : (A.ExMap (SimpHom.comp e.invHom.hom e.toHom.hom)).app n x.1.2 = x.1.2 := by
      rw [hid, exMap_id]
      rfl
    exact hc.symm.trans h2
  right_inv := fun n y => by
    apply Subtype.ext
    dsimp only
    congr 1
    have hc := congrArg (fun φ => φ.app n y.1.2) (exMap_comp A e.toHom.hom e.invHom.hom)
    have hid : SimpHom.comp e.toHom.hom e.invHom.hom = SimpHom.id q.dom := by
      apply simpHom_ext
      intro m z
      exact e.right_inv m z
    have h2 : (A.ExMap (SimpHom.comp e.toHom.hom e.invHom.hom)).app n y.1.2 = y.1.2 := by
      rw [hid, exMap_id]
      rfl
    exact hc.symm.trans h2

private def iterNaiveExOver_i1_iso (A : SimpAdjWithCounit) (w0 : (A.SdObj (stdSimplex 0)).obj 0) :
    ∀ k : Nat, OverIso (iterNaiveExOver A (stdSimplex 1) k i1Over) i1Over
  | 0 => overIso_refl i1Over
  | k + 1 => overIso_trans (naiveExOver_map_iso A (iterNaiveExOver_i1_iso A w0 k)) (naiveExOver_i1_iso A w0)

/-! ## Part 4: Failure of Completeness of the Contravariant Homotopy Structure -/

private def fin2Min (a b : Fin 2) : Fin 2 :=
  if a.val ≤ b.val then a else b

private def fin2Max (a b : Fin 2) : Fin 2 :=
  if a.val ≤ b.val then b else a

private def htpyEquiv_i0Over : SimpHomotopyEquiv i0Over.proj where
  inv := toTerminal (stdSimplex 1)
  left_htpy := Sum.inl {
    hom := {
      app := fun _ p => p.1
      nat := fun _ _ => rfl
    }
    at_zero := fun n x => stdSimplex0_subsingleton n _ _
    at_one := fun _ _ => rfl
  }
  right_htpy := Sum.inl {
    hom := {
      app := fun _ p => {
        fn := fun i => fin2Min (p.1.fn i) (p.2.fn i)
        mono := fun {i j} hij => by
          have h1 := p.1.mono hij
          have h2 := p.2.mono hij
          dsimp only [fin2Min]
          split <;> split <;> omega
      }
      nat := fun _ _ => by
        apply monoMap_ext
        intro _
        rfl
    }
    at_zero := fun n x => by
      apply monoMap_ext
      intro i
      dsimp only [fin2Min, SimpHom.comp, i0Over, toTerminal]
      split
      · rename_i h
        apply Fin.ext
        dsimp only at h ⊢
        omega
      · rfl
    at_one := fun n x => by
      apply monoMap_ext
      intro i
      dsimp only [fin2Min, SimpHom.id]
      split
      · rfl
      · rename_i h
        have hlt := (x.fn i).isLt
        omega
  }

private def htpyEquiv_i1Over : SimpHomotopyEquiv i1Over.proj where
  inv := toTerminal (stdSimplex 1)
  left_htpy := Sum.inl {
    hom := {
      app := fun _ p => p.1
      nat := fun _ _ => rfl
    }
    at_zero := fun n x => stdSimplex0_subsingleton n _ _
    at_one := fun _ _ => rfl
  }
  right_htpy := Sum.inr {
    hom := {
      app := fun _ p => {
        fn := fun i => fin2Max (p.1.fn i) (p.2.fn i)
        mono := fun {i j} hij => by
          have h1 := p.1.mono hij
          have h2 := p.2.mono hij
          dsimp only [fin2Max]
          split <;> split <;> omega
      }
      nat := fun _ _ => by
        apply monoMap_ext
        intro _
        rfl
    }
    at_zero := fun n x => by
      apply monoMap_ext
      intro i
      dsimp only [fin2Max, SimpHom.id]
      split
      · rename_i h
        apply Fin.ext
        dsimp only at h ⊢
        omega
      · rfl
    at_one := fun n x => by
      apply monoMap_ext
      intro i
      dsimp only [fin2Max, SimpHom.comp, i1Over, toTerminal]
      split
      · rfl
      · rename_i h
        have hlt := (x.fn i).isLt
        omega
  }

private theorem rightFib_idOver (S : SimpSet) : RightFib (idOver S) := by
  intro n k _ _ u v hsq
  refine ⟨v, ?_, ?_⟩
  · apply simpHom_ext
    intro m x
    exact (congrArg (fun φ => φ.app m x) hsq).symm
  · apply simpHom_ext
    intro m x
    rfl

private theorem i1ToId_llp_rightFib (E : Over (stdSimplex 1)) (hE : RightFib E) :
    HasLLP i1ToId.hom E.proj := by
  intro u v hsq
  let fromZero : SimpHom (stdSimplex 0) (horn 1 1) := {
    app := fun m _ => ⟨constOne m, ⟨⟨0, Nat.zero_lt_succ 1⟩, Nat.zero_ne_one, fun _ h => by
      have h10 : (1 : Nat) = 0 := congrArg Fin.val h
      cases h10⟩⟩
    nat := fun _ _ => by
      apply Subtype.ext
      apply monoMap_ext
      intro _
      rfl
  }
  have hcomp_incl : SimpHom.comp i1Over.proj (toTerminal (horn 1 1)) = hornIncl 1 1 := by
    apply simpHom_ext
    intro m x
    apply monoMap_ext
    intro t
    dsimp only [SimpHom.comp, i1Over, toTerminal, hornIncl]
    rcases x.2 with ⟨j, hj1, hxj⟩
    have hjlt := j.isLt
    have hj0 : j = ⟨0, Nat.zero_lt_succ 1⟩ := by
      apply Fin.ext
      dsimp only
      omega
    have hne := hxj t
    rw [hj0] at hne
    apply Fin.ext
    dsimp only
    have hlt := (x.1.fn t).isLt
    have hval : (x.1.fn t).val ≠ 0 := fun h => hne (Fin.ext h)
    omega
  have hsq' : SimpHom.comp E.proj (SimpHom.comp u (toTerminal (horn 1 1))) =
      SimpHom.comp v (hornIncl 1 1) := by
    apply simpHom_ext
    intro m x
    have h1 := congrArg (fun φ => φ.app m ((toTerminal (horn 1 1)).app m x)) hsq
    have h2 := congrArg (fun φ => φ.app m x) hcomp_incl
    dsimp only [SimpHom.comp, i1ToId] at h1 h2 ⊢
    rw [h1, h2]
  rcases hE 1 1 Nat.zero_lt_one (Nat.le_refl 1) (SimpHom.comp u (toTerminal (horn 1 1))) v hsq' with
    ⟨l, hl1, hl2⟩
  refine ⟨l, ?_, hl2⟩
  apply simpHom_ext
  intro m x
  have h1 := congrArg (fun φ => φ.app m (fromZero.app m x)) hl1
  dsimp only [SimpHom.comp, hornIncl, fromZero, toTerminal, i1ToId, i1Over] at h1 ⊢
  have hx : ({ fn := fun _ => ⟨0, Nat.zero_lt_one⟩, mono := fun _ => Nat.le_refl 0 } :
      (stdSimplex 0).obj m) = x := stdSimplex0_subsingleton m _ x
  rw [hx] at h1
  exact h1

private theorem not_i0ToId_llp_rightFib :
    ¬ (∀ E : Over (stdSimplex 1), RightFib E → HasLLP i0ToId.hom E.proj) := by
  intro hall
  have hllp := hall i0Over rightFib_i0Over (SimpHom.id (stdSimplex 0)) (SimpHom.id (stdSimplex 1)) (by
    apply simpHom_ext
    intro m x
    rfl)
  rcases hllp with ⟨l, _, hl2⟩
  have h1 := congrArg (fun φ => (φ.app 1 (MonoMap.id 1)).fn ⟨1, Nat.succ_lt_succ Nat.zero_lt_one⟩) hl2
  dsimp only [SimpHom.comp, i0Over, SimpHom.id, MonoMap.id] at h1
  have h01 : (0 : Nat) = 1 := congrArg Fin.val h1
  cases h01

/-! ## Main Theorem Assembly -/

private theorem main_proof : type_of% @OMA.S_mo_51099.main := by
  refine ⟨fun A S q p => ⟨part1_naive_adj A S q p⟩, ?_, ?_, ?_⟩
  · refine ⟨fun k => ?_, fun A hsurj k => ?_⟩
    · refine ⟨⟨iterKanExOver_i1_iso k⟩, fun hR => ?_⟩
      exact not_rightFib_i1Over (transport_rightFib (iterKanExOver_i1_iso k) hR)
    · rcases hsurj (constZero 0) with ⟨x0, _⟩
      let w0 : (A.SdObj (stdSimplex 0)).obj 0 := (A.SdMap (toTerminal (stdSimplex 1))).app 0 x0
      refine ⟨⟨iterNaiveExOver_i1_iso A w0 k⟩, fun hR => ?_⟩
      exact not_rightFib_i1Over (transport_rightFib (iterNaiveExOver_i1_iso A w0 k) hR)
  · exact ⟨⟨rightFib_i0Over, not_leftFib_i0Over⟩, ⟨leftFib_i1Over, not_rightFib_i1Over⟩⟩
  · exact ⟨⟨htpyEquiv_i0Over⟩, ⟨htpyEquiv_i1Over⟩, rightFib_idOver (stdSimplex 1),
      i1ToId_llp_rightFib, not_i0ToId_llp_rightFib⟩

end OMA.P_mo_51099

theorem OMA.solution : type_of% @OMA.S_mo_51099.main :=
  OMA.P_mo_51099.main_proof
