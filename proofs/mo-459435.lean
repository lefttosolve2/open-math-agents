import OMAStatements.S_mo_459435
import Mathlib

/-!
# Solitaire versus competitive chip firing

A separating position exists exactly when some edge has at least three vertices.
The witness has total zero and can be solved in one solitaire move.

Let B consist of the vertices of the large edges. The ordinary graph moves at
vertices outside B generate a subgroup K of the integer configurations.
If an ordinary Laplacian flow from a potential vanishing on B is supported on
B, its pairing with the potential is zero. The graph energy identity then
forces every edge difference to vanish, so the flow is zero. In particular
two distinct vertices of B give distinct unit chips modulo K.

A firing at a vertex outside B cannot change the class modulo K. At a vertex
of B the opponent can change the recipient on just one incident large edge.
The two possible successors have different classes, so at least one avoids
K. With total zero the only nonnegative position is zero. Consequently a
position outside K of total zero cannot be won against all replies.
-/

open OMA.S_mo_459435 Matrix
namespace HypergraphFiring
variable {n : ℕ}

private theorem dot_unit (q : C n) (v : V n) : q ⬝ᵥ unitChip v = q v := by
  simp [dotProduct,unitChip,mul_ite]

private theorem pairing (p q : C n) (O : Finset (V n × V n)) :
    q ⬝ᵥ flow O p = ∑ e ∈ O, (p e.1-p e.2)*(q e.2-q e.1) := by
  rw [flow,dotProduct_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw [dotProduct_smul,dotProduct_sub,dot_unit,dot_unit,zsmul_eq_mul]
  simp

private theorem flow_sub (O : Finset (V n × V n)) (p q : C n) :
    flow O (p-q) = flow O p - flow O q := by
  unfold flow
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; rintro ⟨x,y⟩ _
  simp only [Pi.sub_apply,← sub_smul]; congr 1; ring

private def ordinary (O : Finset (V n × V n)) (L : Finset (Finset (V n))) : AddSubgroup (C n) :=
  AddSubgroup.ofSub {
    c | ∃ p : C n, (∀ e∈L, ∀ v∈e, p v = 0) ∧ flow O p = c }
    ⟨0,0,by simp,by simp [flow]⟩
    (by
      rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩
      exact ⟨p-q,fun e he v hv => by simp [hp e he v hv,hq e he v hv],by simpa [sub_eq_add_neg] using flow_sub O p q⟩)

private theorem unit_difference {O : Finset (V n × V n)} {L : Finset (Finset (V n))}
    {e : Finset (V n)} (he : e∈L) {x y : V n} (hx : x∈e) (hy : y∈e) (hne : x≠y) :
    unitChip x - unitChip y ∉ ordinary O L := by
  rintro ⟨p,hp,eq⟩
  have energy : (∑ f ∈ O, (p f.1-p f.2)^2) = 0 := by
    have h := pairing p p O
    rw [eq,dotProduct_sub,dot_unit,dot_unit,hp e he x hx,hp e he y hy,sub_self] at h
    rw [← neg_eq_zero,← Finset.sum_neg_distrib]
    exact (Finset.sum_congr rfl (fun f _ => by ring)).trans h.symm
  have each := (Finset.sum_eq_zero_iff_of_nonneg (fun f (_ : f∈O) => sq_nonneg (p f.1-p f.2))).mp energy
  have hz : flow O p=0 := by
    apply Finset.sum_eq_zero
    intro f hf
    have z := sq_eq_zero_iff.mp (each f hf)
    simp [z]
  rw [hz] at eq
  have c := congrFun eq x
  simp [unitChip,hne] at c

private theorem mass_move (O : Finset (V n × V n)) (L : Finset (Finset (V n)))
    (v : V n) (r : Finset (V n) → V n) : (1 : C n) ⬝ᵥ move O L v r = 0 := by
  rw [move,dotProduct_add,pairing,dotProduct_sum]
  have h (e : Finset (V n)) :
      (1:C n) ⬝ᵥ (if v∈e then unitChip (r e)-unitChip v else 0) = 0 := by
    split <;> simp [dotProduct_sub,dot_unit]
  simp [h]

private theorem destinations (L : Finset (Finset (V n))) (large : ∀ e∈L, 3≤e.card) (v : V n) :
    ∃ r, Valid L v r := by
  classical
  let pick (e : Finset (V n)) : V n := if h : (e.erase v).Nonempty then h.choose else v
  refine ⟨pick,fun e he hv => ?_⟩
  have card := Finset.card_erase_of_mem hv
  have ne : (e.erase v).Nonempty := Finset.card_pos.mp (by have := large e he; omega)
  have hz := Finset.mem_erase.mp ne.choose_spec
  simpa [pick,ne] using And.intro hz.2 hz.1

private theorem alternatives {O : Finset (V n × V n)} {L : Finset (Finset (V n))}
    (large : ∀ e∈L, 3≤e.card) {v : V n} {e : Finset (V n)} (he : e∈L) (hv : v∈e) :
    ∃ r s, Valid L v r ∧ Valid L v s ∧ move O L v r - move O L v s ∉ ordinary O L := by
  classical
  obtain ⟨r,hr⟩ := destinations L large v
  have hcard : 1 < (e.erase v).card := by rw [Finset.card_erase_of_mem hv]; have := large e he; omega
  obtain ⟨y,hy,hy'⟩ := Finset.exists_mem_ne hcard (r e)
  obtain ⟨hyv,hye⟩ := Finset.mem_erase.mp hy
  let s := Function.update r e y
  have hs : Valid L v s := by
    intro f hf hfv
    by_cases h : f=e
    · subst f; simpa [s] using And.intro hye hyv
    · simpa [s,h] using hr f hf hfv
  refine ⟨r,s,hr,hs,?_⟩
  have diff : move O L v r - move O L v s = unitChip (r e)-unitChip y := by
    unfold move; rw [add_sub_add_left_eq_sub,← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single e]
    · simp [s,hv]
    · intro f _ h; simp [s,h]
    · simp [he]
  rw [diff]; exact unit_difference he (hr e he hv).1 hye hy'.symm

private theorem forced_ordinary {O : Finset (V n × V n)} {L : Finset (Finset (V n))}
    (large : ∀ e∈L, 3≤e.card) {c : C n} (win : Force O L c) :
    (1:C n) ⬝ᵥ c = 0 → c ∈ ordinary O L := by
  induction win with
  | stop c h =>
    intro mass
    have sum : ∑ z, c z=0 := by simpa [dotProduct] using mass
    have z : c=0 := funext (fun i => (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => h i)).mp sum i (Finset.mem_univ i))
    rw [z]; exact (ordinary O L).zero_mem
  | step c v _ ih =>
    intro mass
    have next (r) (hr : Valid L v r) : c+move O L v r ∈ ordinary O L :=
      ih r hr (by rw [dotProduct_add,mass,mass_move,add_zero])
    by_cases incident : ∃ e∈L, v∈e
    · obtain ⟨e,he,hv⟩ := incident
      obtain ⟨r,s,hr,hs,sep⟩ := alternatives (O:=O) large he hv
      have h := (ordinary O L).sub_mem (next r hr) (next s hs)
      exact False.elim (sep (by simpa only [add_sub_add_left_eq_sub] using h))
    · let r : Finset (V n) → V n := fun _ => v
      have none (e) (he : e∈L) : v∉e := fun hv => incident ⟨e,he,hv⟩
      have hr : Valid L v r := fun e he hv => (none e he hv).elim
      have unit : move O L v r ∈ ordinary O L := by
        refine ⟨unitChip v,?_,?_⟩
        · intro e he x hx; have ne : x≠v := by rintro rfl; exact none e he hx
          simp [unitChip,ne]
        · simp [move,Finset.sum_eq_zero (fun e he => if_neg (none e he))]
      simpa using (ordinary O L).sub_mem (next r hr) unit

theorem criterion (O : Finset (V n × V n)) (L : Finset (Finset (V n)))
    (large : ∀ e∈L, 3≤e.card) :
    ((∃ c, Solo O L c ∧ ¬ Force O L c) ↔ L.Nonempty) := by
  constructor
  · rintro ⟨c,sol,noWin⟩
    by_contra! h
    subst L
    apply noWin
    induction sol with
    | stop c h => exact .stop c h
    | step c v r _ _ ih =>
      apply Force.step c v
      intro s _
      simpa [move] using ih
  · rintro ⟨e,he⟩
    have sz := large e he
    obtain ⟨v,hv⟩ := Finset.card_pos.mp (by omega : 0 < e.card)
    obtain ⟨r,s,hr,hs,diff⟩ := alternatives (O:=O) large he hv
    have chooseMove : ∃ p, Valid L v p ∧ move O L v p ∉ ordinary O L := by
      by_cases h : move O L v r ∈ ordinary O L
      · exact ⟨s,hs,fun h' => diff ((ordinary O L).sub_mem h h')⟩
      · exact ⟨r,hr,h⟩
    obtain ⟨p,hp,bad⟩ := chooseMove
    refine ⟨-move O L v p, .step _ v p hp (.stop _ (by simp)),?_⟩
    intro win
    have hm := forced_ordinary large win (by rw [dotProduct_neg,mass_move,neg_zero])
    exact bad ((ordinary O L).neg_mem_iff.mp hm)

end HypergraphFiring

theorem OMA.solution : type_of% @OMA.S_mo_459435.main := by
  intro n O L _ large
  exact HypergraphFiring.criterion O L large
