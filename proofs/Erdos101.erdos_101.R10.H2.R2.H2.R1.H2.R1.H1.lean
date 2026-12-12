import OMAReductions.R_Erdos101_erdos_101_R10_H2_R2_H2_R1_H2_R1

-- Credit: @NathanNT
open Finset MvPolynomial
namespace PlanePruning

private abbrev Pt := Fin 2 → ℝ
private abbrev Ln := Fin 3 → ℝ
private abbrev Poly := MvPolynomial (Fin 2) ℝ
private def hit (l : Ln) (p : Pt) : Prop := l 0 * p 0 + l 1 * p 1 + l 2 = 0
private def normal (l : Ln) : Prop :=
  l 0 ^ 2 + l 1 ^ 2 = 1 ∧ (0 < l 0 ∨ (l 0 = 0 ∧ 0 < l 1))

-- Substitution by the orthogonal projection onto a line fixes both
-- coordinate functions modulo the line equation.
private lemma divide_line (F : Poly) (hF : F ≠ 0) (l : Ln) (hl : normal l)
    (hz : ∀ p, hit l p → eval p F = 0) :
    ∃ G : Poly, G ≠ 0 ∧ G.totalDegree < F.totalDegree ∧
      ∀ p, eval p F = 0 → ¬ hit l p → eval p G = 0 := by
  let R : Poly := C (l 0) * X 0 + C (l 1) * X 1 + C (l 2)
  let g (i : Fin 2) : Poly := X i - R * C (l i.castSucc)
  let u := aeval (R := ℝ) g
  have hn := hl.1
  have hpos : 0 < R.totalDegree := by
    by_contra! h
    have hc := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero h)
    have he : eval ![0,0] R = eval ![l 0,l 1] R := by rw [hc]; simp
    simp [R] at he
    nlinarith
  have hd (P : Poly) : R ∣ P - u P := by
    induction P using MvPolynomial.induction_on with
    | C a => simp [u]
    | add f k h₁ h₂ =>
      rw [map_add,add_sub_add_comm]
      exact dvd_add h₁ h₂
    | mul_X f i ih =>
      rw [map_mul]
      have he : u (X i) = g i := aeval_X _ _
      rw [he,show f * X i - u f * g i =
          (f - u f) * X i + R * (u f * C (l i.castSucc)) by unfold g; ring]
      exact dvd_add (dvd_mul_of_dvd_left ih _) (dvd_mul_right _ _)
  have he (p : Pt) (P : Poly) : eval p (u P) = eval (fun i => eval p (g i)) P := by
    induction P using MvPolynomial.induction_on with
    | C a => simp [u]
    | add f k h₁ h₂ => simp only [map_add,h₁,h₂]
    | mul_X f i ih =>
      rw [map_mul,map_mul,ih,map_mul,eval_X]
      simp [u]
  have hu : u F = 0 := by
    apply MvPolynomial.funext
    intro p
    rw [he,map_zero]
    apply hz
    change l 0 * eval p (X 0 - R * C (l 0)) +
      l 1 * eval p (X 1 - R * C (l 1)) + l 2 = 0
    simp [R]
    linear_combination -(l 0 * p 0 + l 1 * p 1 + l 2) * hn
  obtain ⟨G,hG⟩ := (show R ∣ F by simpa only [hu,sub_zero] using hd F)
  have hr : R ≠ 0 := left_ne_zero_of_mul (hG ▸ hF : R * G ≠ 0)
  have hg : G ≠ 0 := right_ne_zero_of_mul (hG ▸ hF : R * G ≠ 0)
  refine ⟨G,hg,?_,?_⟩
  · rw [hG,totalDegree_mul_of_isDomain hr hg]
    omega
  intro p hp h
  rw [hG,map_mul] at hp
  exact (mul_eq_zero.mp hp).resolve_left (by simpa [R,hit] using h)

private lemma two_points {l r : Ln} {p q : Pt} (hl : normal l) (hr : normal r)
    (hpq : p ≠ q) (hlp : hit l p) (hlq : hit l q) (hrp : hit r p) (hrq : hit r q) : l = r := by
  unfold hit at *
  have det : l 0 * r 1 = l 1 * r 0 := by
    by_cases h : p 0 = q 0
    · have h' : p 1 ≠ q 1 := by
        intro he
        apply hpq
        funext i
        fin_cases i
        · exact h
        · exact he
      apply mul_right_cancel₀ (sub_ne_zero.mpr h')
      linear_combination l 0 * hrp - l 0 * hrq - r 0 * hlp + r 0 * hlq
    apply mul_right_cancel₀ (sub_ne_zero.mpr h)
    linear_combination r 1 * hlp - r 1 * hlq - l 1 * hrp + l 1 * hrq
  let t := l 0 * r 0 + l 1 * r 1
  have a : l 0 = t * r 0 := by
    unfold t
    linear_combination -l 0 * hr.1 + r 1 * det
  have b : l 1 = t * r 1 := by
    unfold t
    linear_combination -l 1 * hr.1 - r 0 * det
  have ht : t = 1 := by
    have he := hl.1
    rw [a,b] at he
    have ht' : (t - 1) * (t + 1) = 0 := by linear_combination he - t ^ 2 * hr.1
    rcases mul_eq_zero.mp ht' with h|h
    · linarith
    have h' : t = -1 := by linarith
    rw [h'] at a b
    rcases hl.2 with x | ⟨x,y⟩ <;> rcases hr.2 with z | ⟨z,w⟩ <;> linarith
  rw [ht,one_mul] at a b
  rw [a,b] at hlp
  funext i
  fin_cases i
  · exact a
  · exact b
  · change l 2 = r 2
    linarith

open scoped Classical in
private lemma pencil (Q : Finset Pt) (L : Finset Ln)
    (rich : ∀ l ∈ L, normal l ∧ (Q.filter (hit l)).card = 4) (p : Pt) :
    (L.filter fun l => hit l p).card ≤ Q.card := by
  classical
  let A := L.filter fun l => hit l p
  have ex (l : Ln) : ∃ q, l ∈ A → q ∈ Q ∧ q ≠ p ∧ hit l q := by
    by_cases h : l ∈ A
    · have hc := (rich l (mem_filter.mp h).1).2
      have hn : ¬ Q.filter (hit l) ⊆ {p} := by
        intro hs
        have := card_le_card hs
        rw [hc,card_singleton] at this
        omega
      obtain ⟨q,hq,hp⟩ := not_subset.mp hn
      obtain ⟨hq,he⟩ := mem_filter.mp hq
      exact ⟨q,fun _ => ⟨hq,fun e => hp (mem_singleton.mpr e),he⟩⟩
    exact ⟨p,fun he => (h he).elim⟩
  choose q hq using ex
  apply card_le_card_of_injOn q (fun l h => (hq l h).1)
  intro l hl r hr he
  have h₁ := (hq l hl).2
  have h₂ := (hq r hr).2
  rw [he] at h₁
  obtain ⟨hl,ha⟩ := mem_filter.mp hl
  obtain ⟨hr,hb⟩ := mem_filter.mp hr
  exact two_points (rich l hl).1 (rich r hr).1 h₂.1 h₁.2 ha h₂.2 hb

end PlanePruning
open PlanePruning

set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R10_H2_R2_H2_R1_H2_R1.H1 := by
  classical
  intro d m Q L F inc canon
  induction d using Nat.strong_induction_on generalizing Q L F with
  | h d ih =>
    intro hQ hF hd hz rich cap
    by_cases h : ∀ l, canon l → ∃ p, inc l p ∧ eval p F ≠ 0
    · exact ⟨Q,L,F,Subset.rfl,Subset.rfl,hF,hd,hz,h,rich,Nat.le_add_right _ _⟩
    push Not at h
    obtain ⟨l,hl,hzero⟩ := h
    obtain ⟨G,hG,hdeg,keep⟩ := divide_line F hF l hl hzero
    let D := Q.filter (inc l)
    let S := Q \ D
    let B := D.biUnion fun p => L.filter fun r => inc r p
    let K := L \ B
    have hc : B.card ≤ 4 * m := by
      calc
        _ ≤ ∑ p ∈ D, (L.filter fun r => inc r p).card := card_biUnion_le
        _ ≤ ∑ _p ∈ D, m := sum_le_sum fun p _ => (pencil Q L rich p).trans hQ
        _ = D.card * m := by simp
        _ ≤ _ := Nat.mul_le_mul_right _ (cap l hl)
    have hS : S ⊆ Q := sdiff_subset
    have hK : K ⊆ L := sdiff_subset
    have hkeep (p : Pt) (hp : p ∈ S) : eval p G = 0 := by
      obtain ⟨hq,hnd⟩ := mem_sdiff.mp hp
      exact keep p (hz p hq) (fun hi => hnd (mem_filter.mpr ⟨hq,hi⟩))
    have hr (r : Ln) (hr : r ∈ K) : canon r ∧ (S.filter (inc r)).card = 4 := by
      obtain ⟨hL,hb⟩ := mem_sdiff.mp hr
      have eq : S.filter (inc r) = Q.filter (inc r) := by
        ext p
        simp only [mem_filter]
        exact ⟨fun hp => ⟨hS hp.1,hp.2⟩,fun hp => ⟨mem_sdiff.mpr ⟨hp.1,fun hD =>
          hb (mem_biUnion.mpr ⟨p,hD,mem_filter.mpr ⟨hL,hp.2⟩⟩)⟩,hp.2⟩⟩
      rw [eq]
      exact rich r hL
    have hcap (r : Ln) (hn : canon r) : (S.filter (inc r)).card ≤ 4 :=
      (card_le_card (filter_subset_filter _ hS)).trans (cap r hn)
    have hlt : G.totalDegree < d := hdeg.trans_le hd
    obtain ⟨S',K',F',hs,hk,hf,hfd,hz',hfree,hr',hbound⟩ :=
      ih G.totalDegree hlt S K G ((card_le_card hS).trans hQ) hG le_rfl hkeep hr hcap
    refine ⟨S',K',F',hs.trans hS,hk.trans hK,hf,hfd.trans hlt.le,hz',hfree,hr',?_⟩
    have hsub : L ⊆ K ∪ B := by
      intro r hL
      by_cases hb : r ∈ B
      · exact mem_union_right _ hb
      exact mem_union_left _ (mem_sdiff.mpr ⟨hL,hb⟩)
    calc
      _ ≤ K.card + B.card := (card_le_card hsub).trans (card_union_le _ _)
      _ ≤ K'.card + 4 * G.totalDegree * m + 4 * m := Nat.add_le_add hbound hc
      _ = K'.card + 4 * (G.totalDegree + 1) * m := by ring
      _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hlt)) _
