import OMAStatements.S_mo_94657
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Tactic.Abel

open OMA.S_mo_94657

namespace OMA.P_mo_94657

abbrev G {A : Type} (_ : AbGrp A) := A

instance group {A : Type} (g : AbGrp A) : AddCommGroup (G g) :=
  letI : Add (G g) := ⟨g.add⟩
  letI : Zero (G g) := ⟨g.zero⟩
  letI : Neg (G g) := ⟨g.neg⟩
  { AddGroup.ofLeftAxioms g.add_assoc g.zero_add
      (fun a => (g.add_comm (g.neg a) a).trans (g.add_neg a)) with
    add_comm := g.add_comm }

def hom {A B : Type} {g : AbGrp A} {h : AbGrp B} (f : G g → G h)
    (hf : ∀ a b, f (a + b) = f a + f b) : G g →+ G h :=
  { toFun := f, map_add' := hf, map_zero' := by
      have e := hf 0 0
      exact (add_right_cancel (show 0 + f 0 = f 0 + f 0 by simpa only [zero_add] using e)).symm }

variable {I Z C U A B E F : Type}
  {gz : AbGrp Z} {gc : AbGrp C} {gu : AbGrp U}
  {ga : AbGrp A} {gb : AbGrp B} {ge : AbGrp E} {gf : AbGrp F}
  {cov : CechCover I} {K : E}
  (S : WeilKostantSetup Z C U A B E F gz gc gu ga gb ge gf)

def delta {T : Type} {g : AbGrp T} (f : I → I → G g) (i j k : I) : G g :=
  f i j + f j k - f i k

lemma delta_rel {T : Type} {g : AbGrp T} (f : I → I → G g) (i j k l : I) :
    delta f j k l + delta f i j l = delta f i k l + delta f i j k := by
  unfold delta
  abel

lemma delta_sub {T : Type} {g : AbGrp T} (f b : I → I → G g) (i j k : I) :
    delta (g := g) (fun i j => f i j - b i j) i j k = delta f i j k - delta b i j k := by
  unfold delta
  rw [sub_add_sub_comm, sub_sub_sub_comm]

lemma map_delta {T V : Type} {g : AbGrp T} {h : AbGrp V}
    (m : G g →+ G h) (f : I → I → G g) (i j k : I) :
    m (delta f i j k) = delta (fun i j => m (f i j)) i j k := by
  simp only [delta, map_sub, map_add]

lemma delta_diff {T : Type} {g : AbGrp T} (f b : I → I → G g) (h : I → G g)
    (i j k : I) (hb : ∀ i j, b i j = f i j - (h j - h i)) :
    delta b i j k = delta f i j k := by
  simp only [delta, hb]
  abel

lemma gauge (a b : I → G gb) (ha : ∀ i, S.d1 (a i) = K) (hb : ∀ i, S.d1 (b i) = K) :
    ∃ h : I → G ga, ∀ i, (hom (g := ga) (h := gb) S.d0 S.d0_add) (h i) = b i - a i := by
  letI : AddCommGroup A := group ga
  letI : AddCommGroup B := group gb
  letI : AddCommGroup E := group ge
  have hl (i : I) : ∃ h : G ga, (hom (g := ga) (h := gb) S.d0 S.d0_add) h = b i - a i := by
    apply S.poincare1
    change (hom (g := gb) (h := ge) S.d1 S.d1_add) (b i - a i) = 0
    rw [map_sub, show (hom (g := gb) (h := ge) S.d1 S.d1_add) (b i) = K from hb i,
      show (hom (g := gb) (h := ge) S.d1 S.d1_add) (a i) = K from ha i, sub_self]
  exact ⟨fun i => Classical.choose (hl i), fun i => Classical.choose_spec (hl i)⟩

lemma datum_cocycle (D : CechDeRhamDatum S cov K) : IsCech2Cocycle gc cov D.c := by
  letI : AddCommGroup A := group ga
  intro i j k l ho
  obtain ⟨h₁, h₂, h₃, h₄⟩ := cov.ov4_faces i j k l ho
  apply S.constA0_inj
  rw [S.constA0_add, S.constA0_add, D.const_c _ _ _ h₁, D.const_c _ _ _ h₂,
    D.const_c _ _ _ h₃, D.const_c _ _ _ h₄]
  exact delta_rel (g := ga) D.f i j k l

lemma datum_independent (D₁ D₂ : CechDeRhamDatum S cov K) :
    Cohomologous2 gc cov D₁.c D₂.c := by
  letI : AddCommGroup A := group ga
  letI : AddCommGroup B := group gb
  letI : AddCommGroup C := group gc
  obtain ⟨h, hh⟩ := gauge S D₂.alpha D₁.alpha D₂.d_alpha D₁.d_alpha
  let f (i j : I) : G ga := (D₁.f i j : G ga) - (D₂.f i j : G ga)
  let b (i j : I) : G ga := f i j - (h j - h i)
  let d := hom (g := ga) (h := gb) S.d0 S.d0_add
  let m := hom (g := gc) (h := ga) S.constA0 S.constA0_add
  have hb (i j : I) : ∃ x : G gc, b i j = m x := by
    apply (S.ker_d0 _).mp
    change d (((D₁.f i j : G ga) - (D₂.f i j : G ga)) - (h j - h i)) = 0
    simp only [map_sub, show d (D₁.f i j) = _ from D₁.d_f i j,
      show d (D₂.f i j) = _ from D₂.d_f i j]
    change ((D₁.alpha j : G gb) - (D₁.alpha i : G gb) - (D₂.alpha j - (D₂.alpha i : G gb))) -
      ((hom (g := ga) (h := gb) S.d0 S.d0_add) (h j) - (hom (g := ga) (h := gb) S.d0 S.d0_add) (h i)) = 0
    rw [hh j, hh i]
    abel
  let w (i j : I) : G gc := Classical.choose (hb i j)
  refine ⟨w, fun i j k ho => S.constA0_inj _ _ ?_⟩
  change m ((D₁.c i j k : G gc) - (D₂.c i j k : G gc)) = m (delta w i j k)
  rw [map_sub, map_delta]
  change m (D₁.c i j k) - m (D₂.c i j k) = delta (fun i j => m (w i j)) i j k
  have hw (i j : I) : m (w i j) = b i j := (Classical.choose_spec (hb i j)).symm
  simp only [hw, show m (D₁.c i j k) = delta (g := ga) D₁.f i j k from D₁.const_c i j k ho,
    show m (D₂.c i j k) = delta (g := ga) D₂.f i j k from D₂.const_c i j k ho]
  rw [delta_diff f b h i j k (fun _ _ => rfl)]
  unfold delta f
  abel

lemma datum_exp (D : CechDeRhamDatum S cov K) (i j k : I) (ho : cov.ov3 i j k) :
    sub gf (gf.add (S.expFunc (D.f i j)) (S.expFunc (D.f j k))) (S.expFunc (D.f i k)) =
      S.constStar (S.seq.exp (D.c i j k)) := by
  letI : AddCommGroup A := group ga
  letI : AddCommGroup F := group gf
  change delta (g := gf) (fun i j => S.expFunc (D.f i j)) i j k = _
  let e := hom (g := ga) (h := gf) S.expFunc S.expFunc_add
  calc
    _ = e (delta (g := ga) D.f i j k) := (map_delta e D.f i j k).symm
    _ = _ := by
      have hc : S.constA0 (D.c i j k) = delta (g := ga) D.f i j k := D.const_c i j k ho
      rw [← hc]
      exact S.expFunc_const _

lemma exactness (seq : ExpExactSeq Z C U gz gc gu) (c : I → I → I → C)
    (hc : IsCech2Cocycle gc cov c) :
    (∃ n : I → I → I → Z, IsCech2Cocycle gz cov n ∧
      Cohomologous2 gc cov c (fun i j k => seq.incl (n i j k))) ↔
    IsCech2Coboundary gu cov (fun i j k => seq.exp (c i j k)) := by
  letI : AddCommGroup Z := group gz
  letI : AddCommGroup C := group gc
  letI : AddCommGroup U := group gu
  classical
  let e := hom (g := gc) (h := gu) seq.exp seq.exp_add
  let m := hom (g := gz) (h := gc) seq.incl seq.incl_add
  constructor
  · rintro ⟨n, _, b, hb⟩
    refine ⟨fun i j => e (b i j), fun i j k ho => ?_⟩
    have hz : e (m (n i j k)) = 0 := (seq.ker_exact _).mpr ⟨_, rfl⟩
    have he := congrArg e (hb i j k ho)
    change e ((c i j k : G gc) - m (n i j k)) = e (delta (g := gc) b i j k) at he
    simp only [map_sub, hz, sub_zero, map_delta] at he
    exact he
  · rintro ⟨b, hb⟩
    let a (i j : I) : G gc := Classical.choose (seq.exp_surj (b i j))
    have ha (i j : I) : e (a i j) = b i j := Classical.choose_spec (seq.exp_surj (b i j))
    have hn (i j k : I) (ho : cov.ov3 i j k) :
        ∃ n : G gz, (c i j k : G gc) - delta a i j k = m n := by
      apply (seq.ker_exact _).mp
      change e ((c i j k : G gc) - delta a i j k) = 0
      rw [map_sub, map_delta]
      simp only [ha, show e (c i j k) = delta (g := gu) b i j k from hb i j k ho, sub_self]
    let n (i j k : I) : G gz := if ho : cov.ov3 i j k then Classical.choose (hn i j k ho) else 0
    have hm (i j k : I) (ho : cov.ov3 i j k) : m (n i j k) = (c i j k : G gc) - delta a i j k := by
      simpa only [n, dif_pos ho] using (Classical.choose_spec (hn i j k ho)).symm
    refine ⟨n, ?_, a, fun i j k ho => ?_⟩
    · intro i j k l ho
      obtain ⟨h₁, h₂, h₃, h₄⟩ := cov.ov4_faces i j k l ho
      apply seq.incl_inj
      change m (n j k l + n i j l) = m (n i k l + n i j k)
      rw [map_add, map_add, hm _ _ _ h₁, hm _ _ _ h₂, hm _ _ _ h₃, hm _ _ _ h₄,
        sub_add_sub_comm, sub_add_sub_comm, delta_rel a i j k l]
      exact congrArg (fun x : G gc => x - (delta a i k l + delta a i j k)) (hc i j k l ho)
    · change (c i j k : G gc) - m (n i j k) = delta a i j k
      rw [hm _ _ _ ho]
      abel

lemma bundle_exp (D : CechDeRhamDatum S cov K) :
    Nonempty (LineBundleWithConnection S cov K) ↔
      IsCech2Coboundary gu cov (fun i j k => S.seq.exp (D.c i j k)) := by
  letI : AddCommGroup A := group ga
  letI : AddCommGroup B := group gb
  letI : AddCommGroup U := group gu
  letI : AddCommGroup F := group gf
  classical
  let e := hom (g := ga) (h := gf) S.expFunc S.expFunc_add
  let m := hom (g := gu) (h := gf) S.constStar S.constStar_add
  let d := hom (g := gf) (h := gb) S.dlog S.dlog_add
  let d₀ := hom (g := ga) (h := gb) S.d0 S.d0_add
  have dm (x : G gu) : d (m x) = 0 := (S.ker_dlog _).mpr ⟨x, rfl⟩
  constructor
  · rintro ⟨L⟩
    obtain ⟨h, hh⟩ := gauge S L.alpha D.alpha L.curv_eq D.d_alpha
    let t (i j : I) : G gf := (e (D.f i j) - (L.g i j : G gf)) - e (h j - h i)
    have ht (i j : I) : ∃ x : G gu, t i j = m x := by
      apply (S.ker_dlog _).mp
      change d (e (D.f i j) - (L.g i j : G gf) - e (h j - h i)) = 0
      have de (x : G ga) : d (e x) = d₀ x := S.dlog_expFunc x
      simp only [map_sub, de, show d₀ (D.f i j) = (D.alpha j : G gb) - (D.alpha i : G gb) from D.d_f i j,
        show d (L.g i j) = (L.alpha j : G gb) - (L.alpha i : G gb) from L.conn_compat i j]
      change _ - ((hom (g := ga) (h := gb) S.d0 S.d0_add) (h j) - (hom (g := ga) (h := gb) S.d0 S.d0_add) (h i)) = _
      rw [hh j, hh i]
      abel
    let b (i j : I) : G gu := Classical.choose (ht i j)
    have hb (i j : I) : m (b i j) = t i j := (Classical.choose_spec (ht i j)).symm
    refine ⟨b, fun i j k ho => S.constStar_inj _ _ ?_⟩
    change m (S.seq.exp (D.c i j k)) = m (delta b i j k)
    rw [map_delta]
    simp only [hb]
    rw [delta_diff (fun i j => e (D.f i j) - (L.g i j : G gf)) t
      (fun i => e (h i)) i j k (fun i j => by unfold t; rw [map_sub])]
    have hL : delta (g := gf) L.g i j k = 0 := sub_eq_zero.mpr (L.cocycle i j k ho)
    calc
      _ = delta (fun i j => e (D.f i j)) i j k := (datum_exp S D i j k ho).symm
      _ = delta (fun i j => e (D.f i j)) i j k - delta (g := gf) L.g i j k := by rw [hL, sub_zero]
      _ = _ := (delta_sub (g := gf) (fun i j => e (D.f i j)) L.g i j k).symm
  · rintro ⟨b, hb⟩
    refine ⟨⟨fun i j => e (D.f i j) - m (b i j), D.alpha, ?_, ?_, D.d_alpha⟩⟩
    · intro i j k ho
      change (e (D.f i j) - m (b i j)) + (e (D.f j k) - m (b j k)) =
        e (D.f i k) - m (b i k)
      apply eq_of_sub_eq_zero
      change delta (fun i j => e (D.f i j) - m (b i j)) i j k = 0
      calc
        _ = delta (fun i j => e (D.f i j)) i j k - delta (fun i j => m (b i j)) i j k :=
          delta_sub (g := gf) (fun i j => e (D.f i j)) (fun i j => m (b i j)) i j k
        _ = 0 := by
          have hb' : S.seq.exp (D.c i j k) = delta (g := gu) b i j k := hb i j k ho
          rw [← map_delta m b i j k, ← hb']
          exact sub_eq_zero.mpr (datum_exp S D i j k ho)
    · intro i j
      change d (e (D.f i j) - m (b i j)) = _
      rw [map_sub, dm, sub_zero]
      exact (S.dlog_expFunc _).trans (D.d_f i j)

lemma flat (L₁ L₂ : LineBundleWithConnection S cov K) :
    ∃ (h : I → A) (z : I → I → U), IsCech1Cocycle gu cov z ∧
      (∀ i, L₂.alpha i = gb.add (L₁.alpha i) (S.d0 (h i))) ∧
      (∀ i j, L₂.g i j = gf.add (L₁.g i j)
        (gf.add (S.expFunc (sub ga (h j) (h i))) (S.constStar (z i j)))) := by
  letI : AddCommGroup A := group ga
  letI : AddCommGroup B := group gb
  letI : AddCommGroup U := group gu
  letI : AddCommGroup F := group gf
  obtain ⟨h, hh⟩ := gauge S L₁.alpha L₂.alpha L₁.curv_eq L₂.curv_eq
  let e := hom (g := ga) (h := gf) S.expFunc S.expFunc_add
  let m := hom (g := gu) (h := gf) S.constStar S.constStar_add
  let d := hom (g := gf) (h := gb) S.dlog S.dlog_add
  let d₀ := hom (g := ga) (h := gb) S.d0 S.d0_add
  let t (i j : I) : G gf := ((L₂.g i j : G gf) - (L₁.g i j : G gf)) - e (h j - h i)
  have ht (i j : I) : ∃ x : G gu, t i j = m x := by
    apply (S.ker_dlog _).mp
    change d ((L₂.g i j : G gf) - (L₁.g i j : G gf) - e (h j - h i)) = 0
    have de (x : G ga) : d (e x) = d₀ x := S.dlog_expFunc x
    simp only [map_sub, de, show d (L₂.g i j) = (L₂.alpha j : G gb) - (L₂.alpha i : G gb) from L₂.conn_compat i j,
      show d (L₁.g i j) = (L₁.alpha j : G gb) - (L₁.alpha i : G gb) from L₁.conn_compat i j]
    change _ - ((hom (g := ga) (h := gb) S.d0 S.d0_add) (h j) - (hom (g := ga) (h := gb) S.d0 S.d0_add) (h i)) = _
    rw [hh j, hh i]
    abel
  let z (i j : I) : G gu := Classical.choose (ht i j)
  have hz (i j : I) : m (z i j) = t i j := (Classical.choose_spec (ht i j)).symm
  refine ⟨h, z, ?_, ?_, ?_⟩
  · intro i j k ho
    apply S.constStar_inj
    change m (z i j + z j k) = m (z i k)
    rw [map_add, hz i j, hz j k, hz i k]
    apply eq_of_sub_eq_zero
    change delta t i j k = 0
    rw [delta_diff (fun i j => (L₂.g i j : G gf) - (L₁.g i j : G gf)) t
      (fun i => e (h i)) i j k (fun i j => by unfold t; rw [map_sub])]
    calc
      _ = delta (g := gf) L₂.g i j k - delta (g := gf) L₁.g i j k := delta_sub (g := gf) L₂.g L₁.g i j k
      _ = 0 := by
        unfold delta
        rw [show (L₂.g i j : G gf) + (L₂.g j k : G gf) = L₂.g i k from L₂.cocycle i j k ho,
          show (L₁.g i j : G gf) + (L₁.g j k : G gf) = L₁.g i k from L₁.cocycle i j k ho]
        abel
  · intro i
    change (L₂.alpha i : G gb) = L₁.alpha i + (hom (g := ga) (h := gb) S.d0 S.d0_add) (h i)
    rw [hh]
    abel
  · intro i j
    change (L₂.g i j : G gf) = L₁.g i j + (e (h j - h i) + m (z i j))
    rw [hz]
    unfold t
    abel

lemma sphere :
    (∃ n : Fin 4 → Fin 4 → Fin 4 → Int, IsCech2Cocycle intAbGrp s2Cover n ∧
      Cohomologous2 intAbGrp s2Cover s2IntegralCocycle (fun i j k => mod2ExpSeq.incl (n i j k))) ∧
    IsCech2Coboundary boolAbGrp s2Cover (fun i j k => mod2ExpSeq.exp (s2IntegralCocycle i j k)) ∧
    ¬ IsCech2Coboundary boolAbGrp s2Cover (fun i j k => mod2ExpSeq.exp (s2NonIntegralCocycle i j k)) ∧
    ¬ (∃ n : Fin 4 → Fin 4 → Fin 4 → Int, IsCech2Cocycle intAbGrp s2Cover n ∧
      Cohomologous2 intAbGrp s2Cover s2NonIntegralCocycle (fun i j k => mod2ExpSeq.incl (n i j k))) := by
  have hn : ¬ IsCech2Coboundary boolAbGrp s2Cover
      (fun i j k => mod2ExpSeq.exp (s2NonIntegralCocycle i j k)) := by
    rintro ⟨b, hb⟩
    have h₁ := hb 1 2 3 rfl
    have h₂ := hb 0 1 3 rfl
    have h₃ := hb 0 2 3 rfl
    have h₄ := hb 0 1 2 rfl
    change (false : G boolAbGrp) = delta (g := boolAbGrp) b 1 2 3 at h₁
    change (false : G boolAbGrp) = delta (g := boolAbGrp) b 0 1 3 at h₂
    change (false : G boolAbGrp) = delta (g := boolAbGrp) b 0 2 3 at h₃
    change (true : G boolAbGrp) = delta (g := boolAbGrp) b 0 1 2 at h₄
    have he := delta_rel (g := boolAbGrp) b 0 1 2 3
    rw [← h₁, ← h₂, ← h₃, ← h₄] at he
    exact Bool.noConfusion he
  have hi : ∃ n : Fin 4 → Fin 4 → Fin 4 → Int, IsCech2Cocycle intAbGrp s2Cover n ∧
      Cohomologous2 intAbGrp s2Cover s2IntegralCocycle (fun i j k => mod2ExpSeq.incl (n i j k)) := by
    refine ⟨s2NonIntegralCocycle, fun _ _ _ _ h => h.elim, fun _ _ => 0, ?_⟩
    intro i j k _
    change (if i.val = 0 ∧ j.val = 1 ∧ k.val = 2 then (2 : Int) else 0) -
      2 * (if i.val = 0 ∧ j.val = 1 ∧ k.val = 2 then (1 : Int) else 0) = 0
    split <;> rfl
  exact ⟨hi, (exactness (cov := s2Cover) mod2ExpSeq s2IntegralCocycle (fun _ _ _ _ h => h.elim)).mp hi, hn,
    fun h => hn ((exactness (cov := s2Cover) mod2ExpSeq s2NonIntegralCocycle (fun _ _ _ _ h => h.elim)).mp h)⟩

end OMA.P_mo_94657

open OMA.P_mo_94657

theorem OMA.solution : type_of% @OMA.S_mo_94657.main := by
  refine ⟨?_, ?_, ?_, ?_, sphere⟩
  · intro Z C U A B E F gz gc gu ga gb ge gf S I cov K D₁ D₂
    exact ⟨datum_cocycle S D₁, datum_independent S D₁ D₂, datum_exp S D₁⟩
  · intro Z C U gz gc gu seq I cov c hc
    exact exactness seq c hc
  · intro Z C U A B E F gz gc gu ga gb ge gf S I cov K D
    have he := bundle_exp S D
    exact ⟨he.trans (exactness S.seq D.c (datum_cocycle S D)).symm, he⟩
  · intro Z C U A B E F gz gc gu ga gb ge gf S I cov K L₁ L₂
    exact flat S L₁ L₂
