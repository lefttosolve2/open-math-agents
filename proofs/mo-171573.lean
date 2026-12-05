import OMAStatements.S_mo_171573
import Mathlib
open OMA.S_mo_171573
open scoped TensorProduct
universe u
theorem OMA.solution : type_of% @OMA.S_mo_171573.main := by
  intro k _
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro f
    constructor
    · rintro ⟨V, G, M, D, r, v, l, h0, ha, hf⟩
      let L : V →ₗ[k] (ℤ → k) := LinearMap.pi (fun n => l.comp (r n))
      refine ⟨L.range, inferInstance, ⟨v, funext fun n => (hf n).symm⟩, ?_⟩
      rintro g ⟨w,rfl⟩ a
      refine ⟨r a w, funext fun n => ?_⟩
      change l (r n (r a w)) = l (r (n+a) w)
      rw [ha]; rfl
    · rintro ⟨W,D,hf,hs⟩
      let r (a : ℤ) : W →ₗ[k] W := { toFun := fun w => ⟨fun n => w.val (n+a), hs _ w.property a⟩, map_add' := by intros; rfl, map_smul' := by intros; rfl }
      refine ⟨W, inferInstance, inferInstance, D, r, ⟨f,hf⟩, (LinearMap.proj 0).comp W.subtype, ?_, ?_, ?_⟩
      · ext w n; change w.val (n+0) = _; simp
      · intro a b; ext w n; change w.val (n+(a+b)) = w.val ((n+a)+b); rw [add_assoc]
      · intro n; change f n = f (0+n); simp
  · have hc (c : k) : RepFun k (fun _ => c) := ⟨k,inferInstance,inferInstance,inferInstance,fun _ => 1,c,LinearMap.id,rfl,by intros; rfl,by intros; rfl⟩
    refine ⟨{ carrier := {f | RepFun k f}, algebraMap_mem' := hc, one_mem' := hc 1, zero_mem' := hc 0, add_mem' := ?_, mul_mem' := ?_ }, fun _ => Iff.rfl⟩
    · rintro f g ⟨V,G,M,D,r,v,l,h0,ha,hf⟩ ⟨W,H,N,E,s,w,t,j0,ja,hg⟩
      refine ⟨V ⊗[k] W,inferInstance,inferInstance,inferInstance,fun n => TensorProduct.map (r n) (s n),v ⊗ₜ[k] w,(LinearMap.mul' k k).comp (TensorProduct.map l t),?_,?_,?_⟩
      · simp [h0,j0,TensorProduct.map_one]
      · intro a b; simp [ha,ja,TensorProduct.map_comp]
      · intro n; change f n * g n = _; simp [hf,hg]
    · rintro f g ⟨V,G,M,D,r,v,l,h0,ha,hf⟩ ⟨W,H,N,E,s,w,t,j0,ja,hg⟩
      refine ⟨V × W,inferInstance,inferInstance,inferInstance,fun n => (r n).prodMap (s n),(v,w),l.coprod t,?_,?_,?_⟩
      · simp [h0,j0]
      · intro a b; simp only [ha,ja]; rfl
      · intro n; change f n + g n = _; rw [hf,hg]; rfl
  · rintro f ⟨V,G,M,D,r,v,l,h0,ha,hf⟩
    exact ⟨V,G,M,D,fun n => r (-n),v,l,by simpa using h0,fun a b => by simpa only [neg_add] using ha (-a) (-b),fun n => hf (-n)⟩
  · rintro f ⟨V,G,M,D,r,v,l,h0,ha,hf⟩
    let B := Module.finBasis k V
    refine ⟨_,fun i a => l (r a (B i)),fun i b => B.coord i (r b v),fun i => ⟨⟨V,G,M,D,r,B i,l,h0,ha,fun _ => rfl⟩,⟨V,G,M,D,r,v,B.coord i,h0,ha,fun _ => rfl⟩⟩,?_⟩
    intro a b
    rw [hf,ha]
    change l (r a (r b v)) = _
    exact (congrArg (fun x => l (r a x)) (B.sum_repr (r b v))).symm.trans (by simp only [map_sum,map_smul,smul_eq_mul,Module.Basis.coord_apply]; simp [mul_comm])
