import OMAStatements.S_mo_139433
import Mathlib
open OMA.S_mo_139433 Set Filter
open scoped Topology
namespace Counter
abbrev X := Bool × (ℤ → Bool)
def act (g : ℤ) (x : X) : X := (x.1, fun i => x.2 (i+g))
def p : X := (false, fun i => decide (i = 0))
noncomputable def F (n : ℕ) := Finset.Icc (0 : ℤ) (n : ℤ)
lemma cardF (n : ℕ) : (F n).card = n+1 := by simp [F, Int.card_Icc]
lemma fol : Folner F := by
  classical
  constructor
  · intro n; exact ⟨0, by simp [F]⟩
  intro g
  have eqn (n : ℕ) : tally (F n) (fun a => -g+a ∈ F n) = (Finset.Icc (max 0 g) (min (n : ℤ) (n+g))).card := by
    unfold tally
    congr 1
    ext a; simp [F]; omega
  have he : ∀ᶠ n : ℕ in atTop, ((tally (F n) (fun a => -g+a ∈ F n) : ℝ) / (F n).card) = 1 - (g.natAbs : ℝ) / ((n:ℝ)+1) := by
    filter_upwards [eventually_ge_atTop g.natAbs] with n hn
    rw [eqn, Int.card_Icc, cardF]
    push_cast
    field_simp
    exact_mod_cast (by omega : (min (n:ℤ) (n+g) + 1 - max 0 g).toNat = (n:ℤ)+1-g.natAbs)
  have ht : Tendsto (fun n : ℕ => 1 - (g.natAbs : ℝ) / ((n:ℝ)+1)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds) : Tendsto (fun n : ℕ => (g.natAbs : ℝ) / ((n:ℝ)+1)) atTop (𝓝 0))
  exact ht.congr' (he.mono fun _ h => h.symm)
lemma tally_le_one {G : Type} (s : Finset G) (P : G → Prop)
    (h : ∀ a b, P a → P b → a = b) : tally s P ≤ 1 := by
  classical
  unfold tally
  apply Finset.card_le_one.mpr
  intro a ha b hb
  exact h a b (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
lemma cap : capacity act F {p} = 0 := by
  classical
  have cnt (n : ℕ) (x : X) : tally (F n) (fun g => act g x ∈ ({p} : Set X)) ≤ 1 := by
    apply tally_le_one
    intro a b ha hb
    have ha' : act a x = p := ha
    have hb' : act b x = p := hb
    have e := congrArg (fun z : X => z.2 0) ha'
    have d := congrArg (fun z : X => z.2 (a-b)) hb'
    simp [act,p] at e d
    by_contra h
    simp [sub_ne_zero.mpr h, e] at d
  unfold capacity
  apply Tendsto.limsup_eq
  apply squeeze_zero (g := fun n : ℕ => (1:ℝ) / (F n).card) (fun n => by positivity)
  · intro n
    apply div_le_div_of_nonneg_right _ (by positivity)
    norm_cast
    apply csSup_le (range_nonempty _)
    rintro y ⟨x,rfl⟩; exact cnt n x
  · simpa [cardF] using (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds) : Tendsto (fun n : ℕ => (1:ℝ) / ((n:ℝ)+1)) atTop (𝓝 0))
end Counter
open Counter
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_139433.main) := by
  intro h
  have t := h ℤ X act (by intro x; simp [act]) (by intro g k x; simp [act,add_comm,add_left_comm]) (by intro g; unfold act; fun_prop) F fol {p} isClosed_singleton cap
  obtain ⟨m,V,g,_,cover,inside,_⟩ := t (Prod.fst ⁻¹' {true}) (isOpen_discrete _ |>.preimage continuous_fst) ⟨(true,p.2),rfl⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp (cover (mem_singleton p))
  have bad := inside i (mem_image_of_mem _ hi)
  change false = true at bad
  contradiction
