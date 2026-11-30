import OMAStatements.S_mo_377176

namespace CofibrationAux

open OMA.S_mo_377176
open Set
open scoped Topology unitInterval
open Topology

lemma inclusion_closed (n : ℕ) : IsClosedEmbedding (inclusion n) := by
  have h : IsClosedEmbedding (Subtype.val : Boundary n → EuclideanSpace ℝ (Fin n)) :=
    Metric.isClosed_sphere.isClosedEmbedding_subtypeVal
  exact IsClosedEmbedding.of_comp
    Metric.isClosed_closedBall.isClosedEmbedding_subtypeVal.isEmbedding h

lemma acyclic_surjective {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [Monoid X] [Monoid Y] {p : X →ₜ* Y} (hp : AcyclicFibration p) :
    Function.Surjective p := by
  have hEmpty (x : Boundary 0) : False := by
    have hx : x.val = 0 := by
      ext j
      exact Fin.elim0 j
    simpa [hx] using x.property
  let : IsEmpty (Boundary 0) := ⟨hEmpty⟩
  let u : C(Boundary 0, X) := ⟨fun x => (hEmpty x).elim, continuous_of_discreteTopology⟩
  intro y
  let v := ContinuousMap.const (Disk 0) y
  obtain ⟨l, _, hl⟩ := hp 0 u v (ContinuousMap.ext fun x => (hEmpty x).elim)
  let x₀ : Disk 0 := ⟨0, by simp⟩
  exact ⟨l x₀, DFunLike.congr_fun hl x₀⟩

abbrev N := Multiplicative ℕ

def gen : N := Multiplicative.ofAdd 1

lemma nat_cofibrant : Cofibrant N := by
  intro X Y _ _ _ _ _ _ p hp u v _
  obtain ⟨a, ha⟩ := acyclic_surjective hp (v gen)
  let l : N →ₜ* X :=
    { toFun := fun n => a ^ n.toAdd
      map_one' := pow_zero _
      map_mul' := fun _ _ => pow_add ..
      continuous_toFun := continuous_of_discreteTopology }
  refine ⟨l, ?_, ?_⟩
  · ext x
    have hx : x = 1 := Subsingleton.elim _ _
    rw [hx]
    exact (map_one _).trans (map_one _).symm
  · ext n
    have hn : gen ^ n.toAdd = n := by
      apply Multiplicative.toAdd.injective
      simp [gen]
    change p (a ^ n.toAdd) = v n
    rw [map_pow, ha, ← map_pow, hn]

structure Heisenberg where
  a : ℝ
  b : ℝ
  c : ℝ

lemma Heisenberg.ext {x y : Heisenberg} (ha : x.a = y.a) (hb : x.b = y.b)
    (hc : x.c = y.c) : x = y := by
  cases x
  cases y
  congr

def coords (x : Heisenberg) : ℝ × ℝ × ℝ := (x.a, x.b, x.c)

instance : TopologicalSpace Heisenberg :=
  TopologicalSpace.induced coords inferInstance

lemma continuous_coords : Continuous coords := continuous_induced_dom

lemma continuous_a : Continuous Heisenberg.a := continuous_fst.comp continuous_coords
lemma continuous_b : Continuous Heisenberg.b :=
  continuous_fst.comp (continuous_snd.comp continuous_coords)
lemma continuous_c : Continuous Heisenberg.c :=
  continuous_snd.comp (continuous_snd.comp continuous_coords)

lemma continuous_mk {X : Type} [TopologicalSpace X] {a b c : X → ℝ}
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) :
    Continuous (fun x => Heisenberg.mk (a x) (b x) (c x)) :=
  continuous_induced_rng.mpr (ha.prodMk (hb.prodMk hc))

instance : Monoid Heisenberg where
  one := ⟨0, 0, 0⟩
  mul x y := ⟨x.a + y.a, x.b + y.b, x.c + y.c + x.a * y.b⟩
  one_mul x := by
    cases x
    change Heisenberg.mk (0 + _) (0 + _) (0 + _ + 0 * _) = _
    simp
  mul_one x := by
    cases x
    change Heisenberg.mk (_ + 0) (_ + 0) (_ + 0 + _ * 0) = _
    simp
  mul_assoc x y z := by
    change
      Heisenberg.mk (x.a + y.a + z.a) (x.b + y.b + z.b)
        (x.c + y.c + x.a * y.b + z.c + (x.a + y.a) * z.b) =
      Heisenberg.mk (x.a + (y.a + z.a)) (x.b + (y.b + z.b))
        (x.c + (y.c + z.c + y.a * z.b) + x.a * (y.b + z.b))
    apply Heisenberg.ext <;> ring

lemma continuous_mul_heisenberg : Continuous (fun x : Heisenberg × Heisenberg => x.1 * x.2) :=
  continuous_mk
    ((continuous_a.comp continuous_fst).add (continuous_a.comp continuous_snd))
    ((continuous_b.comp continuous_fst).add (continuous_b.comp continuous_snd))
    (((continuous_c.comp continuous_fst).add (continuous_c.comp continuous_snd)).add
      ((continuous_a.comp continuous_fst).mul (continuous_b.comp continuous_snd)))

instance : ContinuousMul Heisenberg := ⟨continuous_mul_heisenberg⟩

def evaluation : C(I, Heisenberg) →ₜ* Heisenberg where
  toFun f := f 0
  map_one' := rfl
  map_mul' _ _ := rfl
  continuous_toFun := continuous_eval_const _

lemma extend_coordinate {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [NormalSpace (Y × I)] {e : X → Y} (he : IsClosedEmbedding e) (u : C(X × I, ℝ)) (v : C(Y, ℝ))
    (h : ∀ x, u (x, 0) = v (e x)) :
    ∃ l : C(Y × I, ℝ), (∀ x t, l (e x, t) = u (x, t)) ∧ (∀ y, l (y, 0) = v y) := by
  have he' : IsClosedEmbedding (Prod.map e (fun t : I => t)) :=
    he.prodMap (Homeomorph.refl I).isClosedEmbedding
  obtain ⟨f, hf⟩ := u.exists_extension' he'
  let l : C(Y × I, ℝ) :=
    ⟨fun z => f z - f (z.1, 0) + v z.1,
      (f.continuous.sub (f.continuous.comp (continuous_fst.prodMk continuous_const))).add
        (v.continuous.comp continuous_fst)⟩
  refine ⟨l, ?_, ?_⟩
  · intro x t
    change f (e x, t) - f (e x, 0) + v (e x) = u (x, t)
    have ht : f (e x, t) = u (x, t) := congrFun hf (x, t)
    have h0 : f (e x, 0) = u (x, 0) := congrFun hf (x, 0)
    rw [ht, h0, h]
    ring
  · intro y
    change f (y, 0) - f (y, 0) + v y = v y
    ring

lemma evaluation_acyclic : AcyclicFibration evaluation := by
  intro n u v huv
  have h0 (x : Boundary n) : u x 0 = v (inclusion n x) := DFunLike.congr_fun huv x
  have hu : Continuous (fun z : Boundary n × I => u z.1 z.2) :=
    continuous_eval.comp ((u.continuous.comp continuous_fst).prodMk continuous_snd)
  obtain ⟨la, ha, ha₀⟩ := extend_coordinate (inclusion_closed n)
    ⟨fun z => (u z.1 z.2).a, continuous_a.comp hu⟩
    ⟨fun z => (v z).a, continuous_a.comp v.continuous⟩
    (fun x => congrArg Heisenberg.a (h0 x))
  obtain ⟨lb, hb, hb₀⟩ := extend_coordinate (inclusion_closed n)
    ⟨fun z => (u z.1 z.2).b, continuous_b.comp hu⟩
    ⟨fun z => (v z).b, continuous_b.comp v.continuous⟩
    (fun x => congrArg Heisenberg.b (h0 x))
  obtain ⟨lc, hc, hc₀⟩ := extend_coordinate (inclusion_closed n)
    ⟨fun z => (u z.1 z.2).c, continuous_c.comp hu⟩
    ⟨fun z => (v z).c, continuous_c.comp v.continuous⟩
    (fun x => congrArg Heisenberg.c (h0 x))
  let l : C(Disk n × I, Heisenberg) :=
    ⟨fun z => ⟨la z, lb z, lc z⟩, continuous_mk la.continuous lb.continuous lc.continuous⟩
  refine ⟨l.curry, ?_, ?_⟩
  · ext x t
    change Heisenberg.mk (la (inclusion n x, t)) (lb (inclusion n x, t))
      (lc (inclusion n x, t)) = u x t
    exact Heisenberg.ext (ha x t) (hb x t) (hc x t)
  · ext x
    change Heisenberg.mk (la (x, 0)) (lb (x, 0)) (lc (x, 0)) = v x
    exact Heisenberg.ext (ha₀ x) (hb₀ x) (hc₀ x)

noncomputable def horizontal (n : N) : C(I, Heisenberg) :=
  ⟨fun t => ⟨(t : ℝ) * (n.toAdd : ℝ), 0, 0⟩,
    continuous_mk (continuous_subtype_val.mul continuous_const) continuous_const continuous_const⟩

noncomputable def h : PUnit × N →ₜ* C(I, Heisenberg) where
  toFun z := horizontal z.2
  map_one' := by
    ext t
    change Heisenberg.mk ((t : ℝ) * ((1 : N).toAdd : ℝ)) 0 0 = ⟨0, 0, 0⟩
    simp
  map_mul' x y := by
    ext t
    apply Heisenberg.ext
    · change (t : ℝ) * ((x.2.toAdd + y.2.toAdd : ℕ) : ℝ) =
        (t : ℝ) * (x.2.toAdd : ℝ) + (t : ℝ) * (y.2.toAdd : ℝ)
      push_cast
      ring
    · change (0 : ℝ) = 0 + 0
      ring
    · change (0 : ℝ) = 0 + 0 + _ * 0
      ring
  continuous_toFun := continuous_of_discreteTopology

noncomputable def f : N × N →ₜ* Heisenberg where
  toFun z := ⟨0, (z.1.toAdd : ℝ), 0⟩
  map_one' := by
    change Heisenberg.mk 0 ((1 : N).toAdd : ℝ) 0 = ⟨0, 0, 0⟩
    simp
  map_mul' x y := by
    apply Heisenberg.ext
    · change (0 : ℝ) = 0 + 0
      ring
    · exact Nat.cast_add ..
    · change (0 : ℝ) = 0 + 0 + 0 * _
      ring
  continuous_toFun := continuous_of_discreteTopology

lemma positive_time {g : C(I, Heisenberg)} (hg : (g 0).b = 1) :
    ∃ t : I, 0 < (t : ℝ) ∧ 0 < (g t).b := by
  let s : Set I := {t | 0 < (g t).b}
  have hs : IsOpen s := isOpen_lt continuous_const (continuous_b.comp g.continuous)
  have hzero : (0 : I) ∈ s := by change 0 < (g 0).b; rw [hg]; norm_num
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp hs 0 hzero
  let t : I := ⟨min (ε / 2) 1, ⟨by positivity, min_le_right _ _⟩⟩
  have ht : 0 < (t : ℝ) := lt_min (by linarith) (by norm_num)
  have hball : t ∈ Metric.ball (0 : I) ε := by
    change dist (t : ℝ) 0 < ε
    rw [Real.dist_eq, sub_zero, abs_of_pos ht]
    exact (min_le_left _ _).trans_lt (by linarith)
  exact ⟨t, ht, hsub hball⟩

lemma product_fails :
    ¬ Cofibration ((1 : PUnit →ₜ* N).prodMap (ContinuousMonoidHom.id N)) := by
  intro hcof
  have hsquare :
      evaluation.comp h = f.comp ((1 : PUnit →ₜ* N).prodMap (ContinuousMonoidHom.id N)) := by
    ext z
    change Heisenberg.mk (0 * (z.2.toAdd : ℝ)) 0 0 = ⟨0, ((1 : N).toAdd : ℝ), 0⟩
    simp
  obtain ⟨l, hl, hl'⟩ := hcof _ _ evaluation evaluation_acyclic h f hsquare
  let x : N × N := (1, gen)
  let y : N × N := (gen, 1)
  have hx (t : I) : l x t = ⟨(t : ℝ), 0, 0⟩ := by
    have heq : l x = horizontal gen := DFunLike.congr_fun hl (PUnit.unit, gen)
    rw [heq]
    change Heisenberg.mk ((t : ℝ) * (gen.toAdd : ℝ)) 0 0 = _
    simp [gen]
  have hy : (l y 0).b = 1 := by
    have heq : l y 0 = f y := DFunLike.congr_fun hl' y
    rw [heq]
    change (gen.toAdd : ℝ) = 1
    simp [gen]
  obtain ⟨t, ht, hbt⟩ := positive_time hy
  have hc : l x * l y = l y * l x := by
    rw [← map_mul, ← map_mul, mul_comm x y]
  have hct : l x t * l y t = l y t * l x t :=
    congrArg (fun p : C(I, Heisenberg) => p t) hc
  rw [hx t] at hct
  have hcoord := congrArg Heisenberg.c hct
  change 0 + (l y t).c + (t : ℝ) * (l y t).b =
    (l y t).c + 0 + (l y t).a * 0 at hcoord
  nlinarith [mul_pos ht hbt]

end CofibrationAux

open CofibrationAux

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_377176.main) := by
  intro h
  exact product_fails (h PUnit N N (1 : PUnit →ₜ* N) nat_cofibrant nat_cofibrant)
