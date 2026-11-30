import A24

namespace Erdos1052.Fifth73
def lowWitnessValue (i j : Fin 5) := (row i j).foldr max 0
def witnessFloor : Fin 5 → ℕ := ![137,941,1321,45293,401]
def witnessTags : Fin 5 → List ℕ :=
  ![[137,10529,103308219233,1108161677126609953],
    [941,189977,230512752775793,6889058352154370361793],
    [1321,128307953,165553,42140162533983233],
    [45293,1726313,1237774686436320725873,984905291299292743650178797111957089],
    [401,1181969,1867014467578129,59513723321784968513]]

theorem lowWitness_tagged : ∀ i j : Fin 5, j ≠ 4 → lowWitnessValue i j ∈ witnessTags i := by
  decide +kernel
end Erdos1052.Fifth73
