import A24SmallCertificate

/-! A local certificate lists the children of an ordered-power step. -/
namespace Erdos1052.Fifth73.Search

theorem either_true {a b : Bool} : (a || b)=true ↔ a=true ∨ b=true := by
  cases a <;> cases b <;> decide

def orderedStep (s : State) (next : ℕ → ℕ → Bool) : Bool :=
  let must := owed uniformData s
  let free := s.slots-must.length
  let large := largeLeft uniformData s must
  let diff := s.num-s.den
  let lo := max (s.after+1) ((s.den+diff-1)/diff)
  let hi := s.slots*s.num/diff-1
  if lo > hi then true else
  let onlyMust := free == 0 || (free == large && hi < 1000001^2)
  if !onlyMust && hi.sqrt > 30000 then false else
  let bases := if onlyMust then must else fastPrimesTo hi.sqrt
  baseBranches bases (get s.fixed) fun p =>
    powerFast p (lowerExp s p) lo hi (fun e => allowedMod s (p^e)) (next p)

theorem ordered_mono (s : State) (f g : ℕ → ℕ → Bool)
    (h : ∀ p e, f p e=true → g p e=true) (closed : orderedStep s f=true) :
    orderedStep s g=true := by
  unfold orderedStep at *
  dsimp only at *
  split_ifs at * <;> try assumption
  all_goals
    unfold baseBranches at *
    apply List.all_eq_true.mpr
    intro p hp
    have cp := List.all_eq_true.mp closed p hp
    apply either_true.mpr
    rcases either_true.mp cp with skip|run
    · exact Or.inl skip
    right
    simp only [powerFast_eq] at run ⊢
    apply List.all_eq_true.mpr
    intro e he
    exact either_true.mpr ((either_true.mp (List.all_eq_true.mp run e he)).imp_right (h p e))

def takeOrdered (s : State) (p e : ℕ) := fastSetExact s p e (p^e)

theorem combine_ordered (s : State) (k : ℕ) (keys : List (ℕ×ℕ))
    (live : s.den < s.num ∧ s.slots ≠ 0)
    (cover : orderedStep s (fun p e => keys.contains (p,e))=true)
    (children : ∀ z ∈ keys, runUniform k (takeOrdered s z.1 z.2) []=true) :
    runUniform (k+1) s []=true := by
  have allCases := ordered_mono s _ (fun p e => runUniform k (takeOrdered s p e) [])
    (fun p e hz => children (p,e) (List.contains_iff_mem.mp hz)) cover
  change visitInteger _ _ _ (k+1) s []=true
  rw [visitInteger]
  dsimp only
  simp only [Nat.not_le_of_gt live.1,bne_iff_ne,beq_iff_eq,live.2,decide_false,
    Bool.false_or,Bool.false_eq_true,if_false]
  unfold orderedStep runUniform takeOrdered at allCases
  dsimp only at allCases
  rw [allCases]
  simp
end Erdos1052.Fifth73.Search
