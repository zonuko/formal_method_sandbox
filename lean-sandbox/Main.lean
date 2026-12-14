import LeanSandbox

def main : IO Unit := do
  IO.println s!"Simplex example9: {Simplex.solve Simplex.example9}"
  IO.println s!"Farkas LP 2: {Farkas.formatLPSolution (Farkas.solveLPByFarkas Farkas.lp2A Farkas.lp2b Farkas.lp2c)}"

