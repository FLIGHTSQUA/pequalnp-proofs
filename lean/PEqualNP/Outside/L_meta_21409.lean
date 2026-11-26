import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_21409

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

/-- 12 gates; wires 0 to 3 are the left vertices, 4 to 8 the right ones. -/
def circ : Circuit :=
  ⟨[⟨GateOp.or, [5, 0]⟩, ⟨GateOp.and, [6, 3]⟩, ⟨GateOp.or, [2, 8]⟩, ⟨GateOp.or, [10, 7]⟩, ⟨GateOp.or, [9, 4]⟩, ⟨GateOp.or, [6, 11]⟩, ⟨GateOp.or, [14, 13]⟩, ⟨GateOp.or, [14, 3]⟩, ⟨GateOp.or, [12, 1]⟩, ⟨GateOp.and, [17, 15]⟩, ⟨GateOp.and, [16, 13]⟩, ⟨GateOp.or, [19, 18]⟩], 20⟩

theorem mono : Monotone2 circ := by
  intro g hg
  simp only [circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem rep : Represents (fun (u : Fin 4) (v : Fin 5) => (241404 : ℕ).testBit (5 * u.val + v.val)) circ := by
  decide

end PEqualNP.Outside.L_meta_21409

theorem PEqualNP.Outside.L_meta_21409 :
    PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 4) (v : Fin 5) => (241404 : ℕ).testBit (5 * u.val + v.val)) 12 :=
  ⟨PEqualNP.Outside.L_meta_21409.circ, PEqualNP.Outside.L_meta_21409.mono, by decide,
    PEqualNP.Outside.L_meta_21409.rep⟩
