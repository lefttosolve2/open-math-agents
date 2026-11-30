import Std

/-! Numerical data shared by the search and its modular certificates. -/
namespace Erdos1052.Fifth73.Raw

def seed (i : Fin 5) : Nat :=
  match i.val with
  | 0 => 37
  | 1 => 97
  | 2 => 257
  | 3 => 673
  | _ => 421

def labels : List Nat := [2,3,5,7,13,73,37,97,257,673,421,29,41,61,137,89,10529,17,103308219233,5566657,1108161677126609953,941,233,189977,230512752775793,7681,580417,6889058352154370361793,1321,128307953,193,1601,12097,15377,165553,5857,25409,297693422977,42140162533983233,45293,59417,1726313,1237774686436320725873,15937,56417,984905291299292743650178797111957089,401,1181969,264289,1867014467578129,1217,31821313,211279685857,59513723321784968513]

/-- Twenty successive squarings avoid constructing the unreduced power. -/
def squareIter (m a : Nat) : Nat → Nat
  | 0 => a % m
  | k+1 => let x := squareIter m a k; x*x % m

def wheel : Nat := ((List.range 15625).map (fun i => 1+64*(i+1))).prod

def forbidden (i : Fin 5) : Nat :=
  wheel * labels.prod * (((List.finRange 5).filter (· != i)).map (fun t => seed t^131072-1)).prod

def dyadicPart (i : Fin 5) (j : Nat) : Nat := (seed i^(2^j)+1)/2

end Erdos1052.Fifth73.Raw
