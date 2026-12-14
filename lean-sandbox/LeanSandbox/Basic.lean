set_option pp.fieldNotation.generalized true in

inductive MyNat where
  | zero : MyNat
  | succ (n : MyNat) : MyNat

def MyNat.one := MyNat.succ .zero
def MyNat.two := MyNat.succ .one

def MyNat.add (a b : MyNat) : MyNat := match b with
  | MyNat.zero => a
  | MyNat.succ n => MyNat.succ (MyNat.add a n)

#check MyNat.add .one .one = .two


#reduce MyNat.add .one .one
#reduce MyNat.two

example : MyNat.add .one .one = .two := by rfl

example (P : Prop) (h : P) : P := by
  exact h


example (h : 1 = 2) : 1 = 2 := by
  exact h
example (h : 1 = 2) : 100 = 200 := by
  contradiction
