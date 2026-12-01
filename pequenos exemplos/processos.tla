---- MODULE processos ----
EXTENDS Naturals, Sequences
(* --algorithm processos
\* os processos vão vir e vão alterar estas variáveis
variables
    fila = << >>, \* buffer compartilhado
    trava = FALSE;  \* lock p/ sincronização

define 
    \* invariante olhando para o recurso compartilhado
    FilaNaoEstourada == Len(fila) <= 2
    ExclusaoMutua == ~(pc["Produtor"] = "Produzir" /\ pc["Consumidor"] = "Consumir")
end define;

\* 2. PROCESSO A (Produtor)
process Produtor = "Produtor"
variables itemLocal = 1;  \* essa memória só o produtor vai ver

begin 
    EsperarProduzir:
        while TRUE do
            await ~trava;
        PausarProduzir:
            trava := TRUE;
        Produzir: 
            if Len(fila) < 2 then
                fila := Append(fila, itemLocal);
                if itemLocal < 2 then 
                    itemLocal := itemLocal + 1;
                else 
                    itemLocal := 1;
                end if;       
            else
                skip;
            end if;
        LiberarProduzir: 
            trava := FALSE;
        end while;
end process;

\* 3. PROCESSO B (Consumidor)
process Consumidor = "Consumidor"
variables itemConsumidor = 0;

begin
    EsperarConsumir:
        while TRUE do 
            await ~trava;
        PausaConsumir: 
            trava := TRUE;
        Consumir:
            if Len(fila) > 0 then 
                itemConsumidor := Head(fila);
                fila := Tail(fila);
            else
                skip;
            end if;
        LiberarConsumir:
            trava := FALSE;
        end while;
end process;

end algorithm; *)
\* BEGIN TRANSLATION (chksum(pcal) = "d4e7f9dd" /\ chksum(tla) = "7bdbea8b")
VARIABLES pc, fila, trava

(* define statement *)
FilaNaoEstourada == Len(fila) <= 2
ExclusaoMutua == ~(pc["Produtor"] = "Produzir" /\ pc["Consumidor"] = "Consumir")

VARIABLES itemLocal, itemConsumidor

vars == << pc, fila, trava, itemLocal, itemConsumidor >>

ProcSet == {"Produtor"} \cup {"Consumidor"}

Init == (* Global variables *)
        /\ fila = << >>
        /\ trava = FALSE
        (* Process Produtor *)
        /\ itemLocal = 1
        (* Process Consumidor *)
        /\ itemConsumidor = 0
        /\ pc = [self \in ProcSet |-> CASE self = "Produtor" -> "EsperarProduzir"
                                        [] self = "Consumidor" -> "EsperarConsumir"]

EsperarProduzir == /\ pc["Produtor"] = "EsperarProduzir"
                   /\ ~trava
                   /\ pc' = [pc EXCEPT !["Produtor"] = "PausarProduzir"]
                   /\ UNCHANGED << fila, trava, itemLocal, itemConsumidor >>

PausarProduzir == /\ pc["Produtor"] = "PausarProduzir"
                  /\ trava' = TRUE
                  /\ pc' = [pc EXCEPT !["Produtor"] = "Produzir"]
                  /\ UNCHANGED << fila, itemLocal, itemConsumidor >>

Produzir == /\ pc["Produtor"] = "Produzir"
            /\ IF Len(fila) < 2
                  THEN /\ fila' = Append(fila, itemLocal)
                       /\ IF itemLocal < 2
                             THEN /\ itemLocal' = itemLocal + 1
                             ELSE /\ itemLocal' = 1
                  ELSE /\ TRUE
                       /\ UNCHANGED << fila, itemLocal >>
            /\ pc' = [pc EXCEPT !["Produtor"] = "LiberarProduzir"]
            /\ UNCHANGED << trava, itemConsumidor >>

LiberarProduzir == /\ pc["Produtor"] = "LiberarProduzir"
                   /\ trava' = FALSE
                   /\ pc' = [pc EXCEPT !["Produtor"] = "EsperarProduzir"]
                   /\ UNCHANGED << fila, itemLocal, itemConsumidor >>

Produtor == EsperarProduzir \/ PausarProduzir \/ Produzir
               \/ LiberarProduzir

EsperarConsumir == /\ pc["Consumidor"] = "EsperarConsumir"
                   /\ ~trava
                   /\ pc' = [pc EXCEPT !["Consumidor"] = "PausaConsumir"]
                   /\ UNCHANGED << fila, trava, itemLocal, itemConsumidor >>

PausaConsumir == /\ pc["Consumidor"] = "PausaConsumir"
                 /\ trava' = TRUE
                 /\ pc' = [pc EXCEPT !["Consumidor"] = "Consumir"]
                 /\ UNCHANGED << fila, itemLocal, itemConsumidor >>

Consumir == /\ pc["Consumidor"] = "Consumir"
            /\ IF Len(fila) > 0
                  THEN /\ itemConsumidor' = Head(fila)
                       /\ fila' = Tail(fila)
                  ELSE /\ TRUE
                       /\ UNCHANGED << fila, itemConsumidor >>
            /\ pc' = [pc EXCEPT !["Consumidor"] = "LiberarConsumir"]
            /\ UNCHANGED << trava, itemLocal >>

LiberarConsumir == /\ pc["Consumidor"] = "LiberarConsumir"
                   /\ trava' = FALSE
                   /\ pc' = [pc EXCEPT !["Consumidor"] = "EsperarConsumir"]
                   /\ UNCHANGED << fila, itemLocal, itemConsumidor >>

Consumidor == EsperarConsumir \/ PausaConsumir \/ Consumir
                 \/ LiberarConsumir

Next == Produtor \/ Consumidor

Spec == Init /\ [][Next]_vars

\* END TRANSLATION 

====
