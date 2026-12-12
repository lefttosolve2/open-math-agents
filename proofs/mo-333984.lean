import OMAStatements.S_mo_333984
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Instances.ZMod

open OMA.S_mo_333984
open scoped Manifold ContDiff Topology
open Set

namespace OMA.P_mo_333984

abbrev G := Multiplicative (ZMod 2)
abbrev N := Circle ⊕ Circle
abbrev other : G := Multiplicative.ofAdd 1

theorem group_cases : ∀ g : G, g = 1 ∨ g = other := by decide +kernel

theorem flip_ne : other ≠ (1 : G) := by decide +kernel

theorem flip_mul : other * other = (1 : G) := by decide +kernel

def twoAction {X : Type} (f : X → X) (hf : Function.Involutive f) : MulAction G X where
  smul g x := if g = 1 then x else f x
  one_smul x := if_pos rfl
  mul_smul g h x := by
    change (if g * h = 1 then x else f x) =
      (if g = 1 then (if h = 1 then x else f x) else f (if h = 1 then x else f x))
    rcases group_cases g with rfl | rfl <;> rcases group_cases h with rfl | rfl <;>
      simp [flip_mul, flip_ne, hf x]

lemma smooth_action {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 0)) G]
    {f : X → X} (hf : Function.Involutive f)
    (hs : ContMDiff (𝓡 1) (𝓡 1) ∞ f) :
    letI := twoAction f hf
    ContMDiff ((𝓡 0).prod (𝓡 1)) (𝓡 1) ∞ (fun p : G × X => p.1 • p.2) := by
  letI := twoAction f hf
  intro p
  have h : ∀ᶠ q : G × X in 𝓝 p, q.1 = p.1 := by
    exact continuous_fst.continuousAt (isOpen_discrete ({p.1} : Set G) |>.mem_nhds (by simp))
  by_cases hp : p.1 = 1
  · apply (contMDiff_snd.contMDiffAt (x := p)).congr_of_eventuallyEq
    filter_upwards [h] with q hq
    change (if q.1 = 1 then q.2 else f q.2) = q.2
    simp [hq, hp]
  · apply ((hs.comp contMDiff_snd).contMDiffAt (x := p)).congr_of_eventuallyEq
    filter_upwards [h] with q hq
    change (if q.1 = 1 then q.2 else f q.2) = f q.2
    simp [hq, hp]

def side : N → G := Sum.elim (fun _ => 1) (fun _ => other)

lemma circle_connected : ConnectedSpace Circle := by
  apply (isConnected_iff_connectedSpace (s := Metric.sphere (0 : ℂ) 1)).mp
  apply isConnected_sphere
  · simp
  · norm_num

end OMA.P_mo_333984

open OMA.P_mo_333984

theorem OMA.solution : type_of% @OMA.S_mo_333984.main := by
  letI : Unique (EuclideanSpace ℝ (Fin 0)) :=
    ⟨⟨0⟩, fun x => PiLp.ext fun i => Fin.elim0 i⟩
  letI : ChartedSpace (EuclideanSpace ℝ (Fin 0)) G := ChartedSpace.ofDiscreteTopology
  letI : IsManifold (𝓡 0) ∞ G := IsManifold.of_discreteTopology ∞
  letI : LieGroup (𝓡 0) ∞ G :=
    { compatible := HasGroupoid.compatible
      contMDiff_mul := contMDiff_of_discreteTopology
      contMDiff_inv := contMDiff_of_discreteTopology }
  letI : IsManifold (𝓡 1) ∞ Circle := IsManifold.of_le (n := ω) le_top
  letI : MulAction G Circle := twoAction (fun x : Circle => -x) neg_neg
  have hswap : Function.Involutive (@Sum.swap Circle Circle) := fun x => by cases x <;> rfl
  letI : MulAction G N := twoAction Sum.swap hswap
  have hneg : ContMDiff (𝓡 1) (𝓡 1) ∞ (fun x : Circle => -x) := by
    letI := finrank_real_complex_fact'
    exact contMDiff_neg_sphere (E := ℂ) (n := 1)
  have hm : ContMDiff ((𝓡 0).prod (𝓡 1)) (𝓡 1) ∞ (fun p : G × Circle => p.1 • p.2) :=
    smooth_action neg_neg hneg
  have hn : ContMDiff ((𝓡 0).prod (𝓡 1)) (𝓡 1) ∞ (fun p : G × N => p.1 • p.2) :=
    smooth_action hswap ContMDiff.swap
  refine ⟨G, Circle, N, 0, 1, 1, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, by decide, by decide, hm, hn, ?_, ?_,
    (hm.continuous.prodMk continuous_snd).isProperMap,
    (hn.continuous.prodMk continuous_snd).isProperMap, ?_⟩
  · intro g p h
    rcases group_cases g with rfl | rfl
    · rfl
    · change (if other = 1 then p else -p) = p at h
      exact (Circle.neg_ne_self p (by simpa [flip_ne] using h)).elim
  · intro g q h
    rcases group_cases g with rfl | rfl
    · rfl
    · change (if other = 1 then q else Sum.swap q) = q at h
      cases q <;> simp [flip_ne, Sum.swap] at h
  refine ⟨univ, univ, fun _ => Sum.inl (1 : Circle), isOpen_univ, ⟨1, mem_univ _⟩,
    isOpen_univ, ⟨Sum.inl 1, mem_univ _⟩, fun _ _ => mem_univ _, contMDiffOn_const, ?_⟩
  intro U V s _ _ hU _ _ _ _ hs he
  have hU' : U = univ := univ_subset_iff.mp hU
  have hs' : Continuous s := continuousOn_univ.mp (hU' ▸ hs)
  have hside : Continuous side := continuous_sumElim.mpr ⟨continuous_const, continuous_const⟩
  letI := circle_connected
  have hc := (isPreconnected_univ.image (side ∘ s) (hside.comp hs').continuousOn).subsingleton
  have hsame : side (s (other • (1 : Circle))) = side (s 1) :=
    hc ⟨_, mem_univ _, rfl⟩ ⟨_, mem_univ _, rfl⟩
  rw [he other 1 (hU (mem_univ _))] at hsame
  change side (if other = 1 then s 1 else Sum.swap (s 1)) = side (s 1) at hsame
  cases h : s 1 <;> simp [h, side, flip_ne, Ne.symm flip_ne, Sum.swap] at hsame
