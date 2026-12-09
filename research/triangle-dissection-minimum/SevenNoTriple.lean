import CutSamples
import SevenSupport
import SevenInscribed

open Set OMA.S_oeis_a290653
namespace TriLower

private theorem cut_face (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3 → ℝ) {p : Plane}
    (hc : IsCut b t p) : ∃ i, b.coord i p = 0 := by
  obtain ⟨u,v,uv,rfl⟩ := hc
  obtain ⟨i,iu,iv⟩ : ∃ i : Fin 3, i ≠ u ∧ i ≠ v := by fin_cases u <;> fin_cases v <;> decide
  exact ⟨i,by simp [cut_coord,iu,iv]⟩

private theorem cut_fraction (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3 → ℝ)
    (h0 : ∀ i, 0 < t i) (h1 : ∀ i, t i < 1) {p : Plane} (hc : IsCut b t p)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hp : b.coord i p = 0) :
    b.coord k p = t j ∨ 1-b.coord k p = t k := by
  obtain ⟨u,v,uv,rfl⟩ := hc
  have iu : i ≠ u := by
    rintro rfl
    simp [cut_coord,uv] at hp
    linarith [h1 i]
  have iv : i ≠ v := by
    rintro rfl
    simp [cut_coord,Ne.symm uv] at hp
    linarith [h0 u]
  have cases : (u=j ∧ v=k) ∨ (u=k ∧ v=j) := by omega
  rcases cases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · left; simp [cut_coord,Ne.symm uv]
  · right; simp [cut_coord,uv]

/-- Pairwise-distinct corner scales prevent any non-upright tile from containing three
distinct endpoints of the corner triangles' internal edges. -/
theorem no_three_cuts_on_nonup (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3 → ℝ)
    (h0 : ∀ i, 0 < t i) (h1 : ∀ i, t i < 1) (hinj : Function.Injective t)
    {L s : ℝ} (hL : 0 < L) (sides : ∀ i j, i ≠ j → dist (b i) (b j) = L)
    {T : Set Plane} (shape : IsEquilateralTriangle s T) (hsub : T ⊆ convexHull ℝ (range b))
    (hmiss : ∀ i, b i ∉ T) (nu : ¬ Nonempty (UpTriangle b T)) {P Q R : Plane}
    (cp : IsCut b t P) (cq : IsCut b t Q) (cr : IsCut b t R) (pq : P ≠ Q) (pr : P ≠ R) (qr : Q ≠ R)
    (mp : P ∈ T) (mq : Q ∈ T) (mr : R ∈ T) : False := by
  obtain ⟨i,zi⟩ := cut_face b t cp
  obtain ⟨j,zj⟩ := cut_face b t cq
  obtain ⟨k,zk⟩ := cut_face b t cr
  have nc (i : Fin 3) : ¬ FaceContact b T i := fun H => nu (upright_of_contact b hL sides shape hsub H)
  have ij : i ≠ j := by rintro rfl; exact nc i ⟨_,mp,_,mq,zi,zj,pq⟩
  have ik : i ≠ k := by rintro rfl; exact nc i ⟨_,mp,_,mr,zi,zk,pr⟩
  have jk : j ≠ k := by rintro rfl; exact nc j ⟨_,mq,_,mr,zj,zk,qr⟩
  let p (n : Fin 3) := if n=i then P else if n=j then Q else R
  have eqi : p i = P := by simp [p]
  have eqj : p j = Q := by simp [p,Ne.symm ij]
  have eqk : p k = R := by simp [p,Ne.symm ik,Ne.symm jk]
  have all (n : Fin 3) : n=i ∨ n=j ∨ n=k := by omega
  have mem (n : Fin 3) : p n ∈ T := by
    rcases all n with H|H|H <;> subst n <;> simp [eqi,eqj,eqk,mp,mq,mr]
  have zero (n : Fin 3) : b.coord n (p n) = 0 := by
    rcases all n with H|H|H <;> subst n <;> simp [eqi,eqj,eqk,zi,zj,zk]
  obtain ⟨_,_,eqd⟩ := nonup_support_points b hL sides shape hsub hmiss nu p mem zero
  have d1 := eqd i j ij
  have d2 := eqd j k jk
  have d3 := eqd k i (Ne.symm ik)
  rw [eqi,eqj] at d1
  rw [eqj,eqk] at d2
  rw [eqk,eqi] at d3
  obtain ⟨xy,yz⟩ := inscribed_equilateral b hL sides ij ik jk zi zj zk (d1.trans d2.symm) (d2.trans d3.symm)
  have x := cut_fraction b t h0 h1 cp ij ik jk zi
  have y := cut_fraction b t h0 h1 cq jk (Ne.symm ij) (Ne.symm ik) zj
  have z := cut_fraction b t h0 h1 cr (Ne.symm ik) (Ne.symm jk) ij zk
  rcases x with x | x <;> rcases y with y | y <;> rcases z with z | z <;>
    first | exact hinj.ne ij (by linarith) | exact hinj.ne ik (by linarith) | exact hinj.ne jk (by linarith)

end TriLower
