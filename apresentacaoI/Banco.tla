--------------------------- MODULE Banco ---------------------------
EXTENDS Naturals, TLC

(* --algorithm Banco
variables
    saldo = [A |-> 10, B |-> 10];  \* Duas contas com 10 cada (Total = 20)

process Transferencia \in 1..2
variable quantia = 5;
begin
Transferir:
    if saldo["A"] >= quantia then
        \* A atribuição paralela '||' garante que débito e crédito ocorram atomicamente!
        saldo["A"] := saldo["A"] - quantia ||
        saldo["B"] := saldo["B"] + quantia;
    end if;
end process;

end algorithm; *)
\* BEGIN TRANSLATION (chksum(pcal) = "951b2a42" /\ chksum(tla) = "eeb4d25")
VARIABLES pc, saldo, quantia

vars == << pc, saldo, quantia >>

ProcSet == (1..2)

Init == (* Global variables *)
        /\ saldo = [A |-> 10, B |-> 10]
        (* Process Transferencia *)
        /\ quantia = [self \in 1..2 |-> 5]
        /\ pc = [self \in ProcSet |-> "Transferir"]

Transferir(self) == /\ pc[self] = "Transferir"
                    /\ IF saldo["A"] >= quantia[self]
                          THEN /\ saldo' = [saldo EXCEPT !["A"] = saldo["A"] - quantia[self],
                                                         !["B"] = saldo["B"] + quantia[self]]
                          ELSE /\ TRUE
                               /\ saldo' = saldo
                    /\ pc' = [pc EXCEPT ![self] = "Done"]
                    /\ UNCHANGED quantia

Transferencia(self) == Transferir(self)

(* Allow infinite stuttering to prevent deadlock on termination. *)
Terminating == /\ \A self \in ProcSet: pc[self] = "Done"
               /\ UNCHANGED vars

Next == (\E self \in 1..2: Transferencia(self))
           \/ Terminating

Spec == Init /\ [][Next]_vars

Termination == <>(\A self \in ProcSet: pc[self] = "Done")

\* END TRANSLATION 
\* Invariante 1: O dinheiro total nunca pode sumir nem ser criado do nada
ConservacaoTotal == saldo["A"] + saldo["B"] = 20

\* Invariante 2: Nenhuma conta pode ficar negativa
NaoNegativo == saldo["A"] >= 0 /\ saldo["B"] >= 0

=============================================================================
