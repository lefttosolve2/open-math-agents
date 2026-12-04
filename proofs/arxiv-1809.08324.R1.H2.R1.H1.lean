import OMAReductions.R_arxiv_1809_08324_R1_H2_R1
import Mathlib

open scoped Pointwise
private def q1 {X : Type*} (x : X) (f : ℕ → X) : ℕ → X
  | 0 => x
  | i+1 => f i

private def Reach {p : ℕ} (R T : Finset (ZMod p)) (n : ℕ) (x : ZMod p) : Prop :=
  ∀ z, ∃ a b : ℕ → ZMod p, a 0 = z ∧ a n = z+x ∧
    ∀ i < n, b i - a i ∈ R ∧ a (i+1) - b i ∈ T

private theorem q2 {p n : ℕ} {R T : Finset (ZMod p)} {x u v : ZMod p}
    (h : Reach R T n x) (hu : u ∈ R) (hv : v ∈ T) : Reach R T (n+1) (x+(u+v)) := by
  intro z
  obtain ⟨a,b,ha,he,hw⟩ := h (z+u+v)
  refine ⟨q1 z a, q1 (z+u) b, rfl, ?_, ?_⟩
  · change a n = _; rw [he]; abel
  · intro i hi; cases i with
    | zero => change z+u-z ∈ R ∧ a 0-(z+u) ∈ T; simpa [ha] using And.intro hu hv
    | succ i => exact hw i (by omega)

private def q3 {p : ℕ} (D : Finset (ZMod p)) : ℕ → Finset (ZMod p)
  | 0 => {0}
  | n+1 => q3 D n + insert 0 D

private theorem q4 {p : ℕ} (R T : Finset (ZMod p)) (n : ℕ) {x : ZMod p}
    (hx : x ∈ q3 (R+T) n) : ∃ j ≤ n, Reach R T j x := by
  induction n generalizing x with
  | zero =>
    have : x=0 := by simpa [q3] using hx
    subst x; exact ⟨0,le_rfl, fun z => ⟨fun _ => z,fun _ => z,rfl,(add_zero z).symm,by omega⟩⟩
  | succ n ih =>
    obtain ⟨y,hy,d,hd,rfl⟩ := Finset.mem_add.mp hx
    obtain ⟨j,hj,hr⟩ := ih hy
    rcases Finset.mem_insert.mp hd with rfl | hd
    · exact ⟨j,by omega,by simpa using hr⟩
    · obtain ⟨u,hu,v,hv,rfl⟩ := Finset.mem_add.mp hd
      exact ⟨j+1,by omega,q2 hr hu hv⟩

theorem OMA.solution : OMA.R_arxiv_1809_08324_R1_H2_R1.H1 := by
  intro k p hk hp R T hR hT z5
  classical
  letI : Fact p.Prime := ⟨hp⟩
  let D := R+T
  have hD : D.Nonempty := Finset.add_nonempty.mpr ⟨hR,hT⟩
  have z6 : p ≤ k*D.card := by
    have h := ZMod.cauchy_davenport hp hR hT
    change min p (R.card + T.card - 1) ≤ D.card at h
    rcases min_le_iff.mp h with h | h
    · exact h.trans (by simpa using Nat.mul_le_mul_right D.card hk)
    · have hr := Finset.card_pos.mpr hR
      have m := Nat.mul_le_mul_left k h
      have v := Nat.mul_le_mul_right (R.card-1) hk
      rw [show R.card+T.card-1 = T.card+(R.card-1) by omega, Nat.mul_add] at m
      simp only [one_mul] at v; omega
  by_contra hbad
  have z1 (i : ℕ) (hi : i < k) : (0 : ZMod p) ∉ q3 D i + D := by
    intro hz
    obtain ⟨x,hx,d,hd,hz⟩ := Finset.mem_add.mp hz
    obtain ⟨u,hu,v,hv,rfl⟩ := Finset.mem_add.mp hd
    obtain ⟨j,hj,hr⟩ := q4 R T i hx
    obtain ⟨a,b,ha,he,hw⟩ := q2 hr hu hv 0
    exact hbad ⟨j+1,by omega,by omega,a,b,by simpa [hz,ha] using he,hw⟩
  have z0 (i : ℕ) : (0 : ZMod p) ∈ q3 D i := by
    induction i with
    | zero => simp [q3]
    | succ i ih => exact Finset.mem_add.mpr ⟨0,ih,0,Finset.mem_insert_self _ _,zero_add _⟩
  have z3 : 0 ∉ D := fun h => z1 0 (by omega) (Finset.mem_add.mpr ⟨0,z0 0,0,h,zero_add _⟩)
  have z2 (i : ℕ) (hi : i ≤ k) : 1 + i*D.card ≤ (q3 D i).card := by
    induction i with
    | zero => simp [q3]
    | succ i ih =>
      have ha := ih (by omega)
      have hn : (q3 D i).Nonempty := ⟨0,z0 i⟩
      have lt : (q3 D i + D).card < p := by
        have z4 : q3 D i+D ≠ Finset.univ := fun e => z1 i (by omega) (e ▸ Finset.mem_univ _)
        simpa [ZMod.card] using Finset.card_lt_card (Finset.ssubset_univ_iff.mpr z4)
      have hc := ZMod.cauchy_davenport hp hn hD
      have hd := ZMod.cauchy_davenport hp hn (Finset.insert_nonempty 0 D)
      rw [Finset.card_insert_of_notMem z3] at hd
      change 1+(i+1)*D.card ≤ (q3 D i+insert 0 D).card
      rw [Nat.add_mul, one_mul]
      omega
  have g := z2 k le_rfl
  have c : (q3 D k).card ≤ p := by simpa [ZMod.card] using (q3 D k).card_le_univ
  omega
