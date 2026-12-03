import OMAStatements.S_mo_378880

namespace D8Midsection
open OMA.S_mo_378880
abbrev V := Fin 3 → ℝ

def A : V := ![-1,0,1]
noncomputable def B : V := ![-1,1/2,1/2]
noncomputable def C : V := ![-1/2,-1/2,1]
def O : V := ![0,0,0]
def quad : Set V := {A,B,C,O}
def Q : Set V := {x | -1 ≤ x 0 ∧ x 0 ≤ x 1 ∧ x 1 ≤ x 2 ∧ x 2 ≤ 1}

lemma convex_Q : Convex ℝ Q := by
  intro x hx y hy a b ha hb hab
  change -1 ≤ a*x 0+b*y 0 ∧ a*x 0+b*y 0 ≤ a*x 1+b*y 1 ∧
    a*x 1+b*y 1 ≤ a*x 2+b*y 2 ∧ a*x 2+b*y 2 ≤ 1
  rcases hx with ⟨hx0,hx1,hx2,hx3⟩
  rcases hy with ⟨hy0,hy1,hy2,hy3⟩
  constructor
  · nlinarith
  constructor
  · nlinarith
  constructor <;> nlinarith

lemma hull_bounds : convexHull ℝ (Set.range vert) ⊆ Q := by
  apply convexHull_min _ convex_Q
  rintro x ⟨i,rfl⟩
  fin_cases i <;> norm_num [Q,vert]

lemma two_smul_mem {S : Set V} (hs : Convex ℝ S) (h0 : (0:V) ∈ S)
    {X Y : V} (hX : X ∈ S) (hY : Y ∈ S) {u v : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u+v ≤ 1) : u • X+v • Y ∈ S := by
  let w : Fin 3 → ℝ := ![u,v,1-u-v]
  let z : Fin 3 → V := ![X,Y,0]
  have hnon (i : Fin 3) : 0 ≤ w i := by
    fin_cases i
    · exact hu
    · exact hv
    · change 0 ≤ 1-u-v
      linarith
  have hsum : ∑ i : Fin 3,w i=1 := by simp [w,Fin.sum_univ_three]
  have hmem (i : Fin 3) : z i ∈ S := by
    fin_cases i
    · exact hX
    · exact hY
    · exact h0
  have hh : (∑ i : Fin 3,w i • z i) ∈ S :=
    hs.sum_mem (fun i _ => hnon i) hsum (fun i _ => hmem i)
  simpa [w,z,Fin.sum_univ_three] using hh

lemma convex_plane : Convex ℝ {x : V | x 0+x 1+x 2=0} := by
  intro x hx y hy a b ha hb hab
  change (a*x 0+b*y 0)+(a*x 1+b*y 1)+(a*x 2+b*y 2)=0
  change x 0+x 1+x 2=0 at hx
  change y 0+y 1+y 2=0 at hy
  nlinarith

lemma convex_P2 : Convex ℝ P2 := (convex_convexHull ℝ (Set.range vert)).inter convex_plane
end D8Midsection

namespace D8Midsection
open OMA.S_mo_378880
lemma combo_vert (i j : Fin 4) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) :
    a • vert i+b • vert j ∈ convexHull ℝ (Set.range vert) :=
  (convex_convexHull ℝ (Set.range vert)) (subset_convexHull ℝ _ (Set.mem_range_self i))
    (subset_convexHull ℝ _ (Set.mem_range_self j)) ha hb hab

lemma vertices_mem : quad ⊆ P2 := by
  intro x hx
  simp only [quad,Set.mem_insert_iff,Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · have he : (1/2:ℝ) • vert 1+(1/2:ℝ) • vert 2=A := by
      funext i;fin_cases i <;> norm_num [vert,A]
    exact ⟨he ▸ combo_vert 1 2 (1/2) (1/2) (by norm_num) (by norm_num) (by norm_num),by norm_num [A,Matrix.cons_val_two]⟩
  · have he : (3/4:ℝ) • vert 1+(1/4:ℝ) • vert 3=B := by
      funext i;fin_cases i <;> norm_num [vert,B]
    exact ⟨he ▸ combo_vert 1 3 (3/4) (1/4) (by norm_num) (by norm_num) (by norm_num),by norm_num [B,Matrix.cons_val_two]⟩
  · have he : (1/4:ℝ) • vert 0+(3/4:ℝ) • vert 2=C := by
      funext i;fin_cases i <;> norm_num [vert,C]
    exact ⟨he ▸ combo_vert 0 2 (1/4) (3/4) (by norm_num) (by norm_num) (by norm_num),by norm_num [C,Matrix.cons_val_two]⟩
  · have he : (1/2:ℝ) • vert 0+(1/2:ℝ) • vert 3=O := by
      funext i;fin_cases i <;> norm_num [vert,O]
    exact ⟨he ▸ combo_vert 0 3 (1/2) (1/2) (by norm_num) (by norm_num) (by norm_num),by norm_num [O,Matrix.cons_val_two]⟩

lemma subset_hull : P2 ⊆ convexHull ℝ quad := by
  intro x hx
  have hq := hull_bounds hx.1
  change -1 ≤ x 0 ∧ x 0 ≤ x 1 ∧ x 1 ≤ x 2 ∧ x 2 ≤ 1 at hq
  have hp : x 0+x 1+x 2=0 := hx.2
  have hs := convex_convexHull ℝ quad
  have hA : A ∈ convexHull ℝ quad := subset_convexHull ℝ _ (by simp [quad])
  have hB : B ∈ convexHull ℝ quad := subset_convexHull ℝ _ (by simp [quad])
  have hC : C ∈ convexHull ℝ quad := subset_convexHull ℝ _ (by simp [quad])
  have hO : (0:V) ∈ convexHull ℝ quad := by
    have ho : O=(0:V) := by funext i;fin_cases i <;> rfl
    rw [← ho]
    exact subset_convexHull ℝ _ (by simp [quad])
  by_cases hx1 : 0 ≤ x 1
  · have hh := two_smul_mem hs hO hA hB
      (show 0 ≤ x 2-x 1 by linarith [hq.2.2.1])
      (show 0 ≤ 2*x 1 by linarith)
      (show (x 2-x 1)+2*x 1 ≤ 1 by linarith [hq.1])
    have he : (x 2-x 1) • A+(2*x 1) • B=x := by
      funext i
      fin_cases i
      · norm_num [A,B,Matrix.cons_val_two] <;> (change _=x (0:Fin 3);linarith)
      · norm_num [A,B,Matrix.cons_val_two] <;> (change _=x (1:Fin 3);linarith)
      · norm_num [A,B,Matrix.cons_val_two] <;> (change _=x (2:Fin 3);linarith)
    exact he ▸ hh
  · have hh := two_smul_mem hs hO hA hC
      (show 0 ≤ x 1-x 0 by linarith [hq.2.1])
      (show 0 ≤ -2*x 1 by linarith)
      (show (x 1-x 0)+(-2*x 1) ≤ 1 by linarith [hq.2.2.2])
    have he : (x 1-x 0) • A+(-2*x 1) • C=x := by
      funext i
      fin_cases i
      · norm_num [A,C,Matrix.cons_val_two] <;> (change _=x (0:Fin 3);linarith)
      · norm_num [A,C,Matrix.cons_val_two] <;> (change _=x (1:Fin 3);linarith)
      · norm_num [A,C,Matrix.cons_val_two] <;> (change _=x (2:Fin 3);linarith)
    exact he ▸ hh

lemma whole : P2=convexHull ℝ
    {![-1,0,1],![-1,1/2,1/2],![-1/2,-1/2,1],![0,0,0]} := by
  change P2=convexHull ℝ quad
  exact Set.Subset.antisymm subset_hull (convexHull_min vertices_mem convex_P2)
end D8Midsection

theorem OMA.solution : type_of% @OMA.S_mo_378880.main := D8Midsection.whole
