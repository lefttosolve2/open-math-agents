import ProfileEnergy
namespace TriLower
open Finset
variable {V : Type*} [Fintype V] [LinearOrder V]

private theorem harmonic_nonpos (out : V → Finset V) (s t : V) (f : V → ℝ)
    (hs : f s≤0) (ht : f t≤0)
    (step : ∀ i, i≠s → i≠t → ∃ j ∈ out i, i<j)
    (harm : ∀ i,i≠s → i≠t → ∑ j∈out i,(f j-f i)=0) : ∀ i,f i≤0 := by
  classical
  intro a
  by_contra! bad
  obtain ⟨q,_,maxf⟩ := Finset.univ.exists_max_image f ⟨a,Finset.mem_univ _⟩
  let peaks := Finset.univ.filter (fun i => f i=f q)
  obtain ⟨i,im,maxi⟩ := peaks.exists_max_image id ⟨q,by simp [peaks]⟩
  have fi : f i=f q := (Finset.mem_filter.mp im).2
  have large : 0<f i := fi ▸ bad.trans_le (maxf a (Finset.mem_univ _))
  have neS : i≠s := fun e => large.not_ge (e ▸ hs)
  have neT : i≠t := fun e => large.not_ge (e ▸ ht)
  obtain ⟨j,hj,ij⟩ := step i neS neT
  have lim (k : V) : f k-f i≤0 := sub_nonpos.mpr (fi ▸ maxf k (Finset.mem_univ _))
  have z := (Finset.sum_eq_zero_iff_of_nonpos (fun k _=>lim k)).mp (harm i neS neT) j hj
  have jm : j∈peaks := Finset.mem_filter.mpr ⟨Finset.mem_univ _,(sub_eq_zero.mp z).trans fi⟩
  exact ij.not_ge (maxi j jm)

/-- The boundary data determine every internal height, even for a nonsymmetric
directed graph. An outgoing edge to a higher index suffices at each internal vertex. -/
theorem harmonic_height_unique (out : V → Finset V) (s t : V) (x y : V → ℝ)
    (start : x s=y s) (finish : x t=y t)
    (step : ∀ i,i≠s → i≠t → ∃ j∈out i,i<j)
    (hx : ∀ i,i≠s → i≠t → ∑ j∈out i,(x j-x i)=0)
    (hy : ∀ i,i≠s → i≠t → ∑ j∈out i,(y j-y i)=0) : x=y := by
  have le {f g : V→ℝ} (beg : f s=g s) (en : f t=g t)
      (hf : ∀ i,i≠s → i≠t → ∑ j∈out i,(f j-f i)=0)
      (hg : ∀ i,i≠s → i≠t → ∑ j∈out i,(g j-g i)=0) : ∀ i,f i≤g i := by
    have h := harmonic_nonpos out s t (fun i=>f i-g i) (by simp [beg]) (by simp [en]) step (by
      intro i is it
      calc
        _ = ∑ j∈out i,((f j-f i)-(g j-g i)) := Finset.sum_congr rfl (fun j _=>by ring)
        _ = 0 := by rw [Finset.sum_sub_distrib,hf i is it,hg i is it,sub_zero])
    exact fun i => sub_nonpos.mp (h i)
  funext i
  exact le_antisymm (le start finish hx hy i) (le start.symm finish.symm hy hx i)

/-- Integer row equations certify a proposed height vector for one ordered axis.
The certificate itself imposes no ordering on the proposed integer heights. -/
theorem harmonic_height_certificate (out : V → Finset V) (s t : V) (H : V → ℝ)
    (q : V → ℤ) (D : ℤ) (h0 : H s=0) (h1 : H t=1) (q0 : q s=0) (qt : q t=D)
    (step : ∀ i,i≠s → i≠t → ∃ j∈out i,i<j)
    (actual : ∀ i,i≠s → i≠t → ∑ j∈out i,(H j-H i)=0)
    (cert : ∀ i,i≠s → i≠t → ∑ j∈out i,(q j-q i)=0) :
    ∀ i,(D:ℝ)*H i=q i := by
  apply congrFun
  apply harmonic_height_unique out s t (fun i=>(D:ℝ)*H i) (fun i=>(q i:ℝ)) (by simp [h0,q0]) (by simp [h1,qt]) step
  · intro i hs ht
    simp_rw [←mul_sub,←Finset.mul_sum,actual i hs ht,mul_zero]
  · intro i hs ht
    exact_mod_cast cert i hs ht

end TriLower
