; An error must be reported immediately and not turned into "unknown" at the
; time limit (-t).
(set-logic QF_BV)
(declare-const a (_ BitVec 12))
(assert (= ((_ extract 15 0) a) #x0000))
(check-sat)
